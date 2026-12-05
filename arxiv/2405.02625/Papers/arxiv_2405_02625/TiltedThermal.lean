module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Padilla-Garza, Luke Peilen, Eric
   Thoma, "Emergence of a Poisson process in weakly interacting particle systems",
   arXiv:2405.02625, https://arxiv.org/abs/2405.02625. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02625.PointProcessAppendix
public import Papers.arxiv_2405_02625.SymmetricCorrelation
public import Papers.arxiv_2405_02625.ThermalConvergence

/-!
# Alternating Inclusion-Exclusion and Tilted Thermal Equilibrium Stability

Supporting identities and quantitative thermal stability estimates for Section 6 of
Padilla-Garza, Peilen, and Thoma (`arXiv:2405.02625`):
- `elemSymm`, `altPartialSum`, `abs_prod_one_sub_sub_altPartialSum_le`: truncated alternating
  elementary symmetric expansion bound for `∏_{i=1}^N (1 - u_i)` (`u_i ∈ [0, 1]`).
- `tiltedPotential`, `isAdmissiblePotential_tiltedPotential`, `hamiltonian_split_prefix`, and
  `localPointProcessCorrelation_eq_gibbsExpectation`: exact conditional Gibbs representation of
  the `k`-point correlation function via the rescaled external potential
  `Ṽ_{N,k}(x) = (N / (N - k)) V(x)`.
- `thermalDensity_tilted_L1_sub_le`: quantitative Pinsker/KL proximity bound
  `‖μ_{(N-k)β}^{Ṽ_{N,k}} - μ_{Nβ}^V‖_{L^1} ≤ 4 √(k β g(0))`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InformationTheory MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction ENNReal Finset NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_02625

/-! ### Elementary alternating inclusion-exclusion bound for Laplace functionals -/

section AlternatingInclusionExclusion

/-- Elementary symmetric polynomial `e_m(u_1, …, u_N)` of degree `m`. -/
def elemSymm {N : ℕ} (u : Fin N → ℝ) (m : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∏ i ∈ s, u i

/-- Definitional formula for `elemSymm`. -/
theorem elemSymm_def {N : ℕ} (u : Fin N → ℝ) (m : ℕ) :
    elemSymm u m = ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∏ i ∈ s, u i := rfl

/-- `M`-th truncated alternating elementary symmetric expansion `∑_{m=0}^M (-1)^m e_m(u)`. -/
def altPartialSum {N : ℕ} (u : Fin N → ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), (-1 : ℝ) ^ m * elemSymm u m

/-- Definitional formula for `altPartialSum`. -/
theorem altPartialSum_def {N : ℕ} (u : Fin N → ℝ) (M : ℕ) :
    altPartialSum u M = ∑ m ∈ Finset.range (M + 1), (-1 : ℝ) ^ m * elemSymm u m := rfl

private lemma elemSymm_zero {N : ℕ} (u : Fin N → ℝ) : elemSymm u 0 = 1 := by
  simp [elemSymm]

private lemma elemSymm_zero_len (u : Fin 0 → ℝ) {m : ℕ} (hm : 1 ≤ m) : elemSymm u m = 0 := by
  unfold elemSymm
  have hempty : ((Finset.univ : Finset (Fin 0)).powersetCard m) = ∅ := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
    intro _ hcard
    have hle : s.card ≤ 0 := by simpa using Finset.card_le_univ s
    omega
  rw [hempty, Finset.sum_empty]

private lemma elemSymm_succ_zero {N : ℕ} (u : Fin (N + 1) → ℝ) :
    elemSymm u 0 = elemSymm (Fin.init u) 0 := by
  simp [elemSymm]

private lemma elemSymm_succ_succ {N : ℕ} (u : Fin (N + 1) → ℝ) (m : ℕ) :
    elemSymm u (m + 1) =
      elemSymm (Fin.init u) (m + 1) + u (Fin.last N) * elemSymm (Fin.init u) m := by
  unfold elemSymm
  let last : Fin (N + 1) := Fin.last N
  let P := (Finset.univ : Finset (Fin (N + 1))).powersetCard (m + 1)
  let emb : Fin N ↪ Fin (N + 1) := ⟨Fin.castSucc, Fin.castSucc_injective N⟩
  have hsplit : (∑ s ∈ P, ∏ i ∈ s, u i) =
      (∑ s ∈ P with last ∉ s, ∏ i ∈ s, u i) + ∑ s ∈ P with last ∈ s, ∏ i ∈ s, u i :=
    (Finset.sum_filter_add_sum_filter_not P (fun s ↦ last ∈ s) _).symm.trans (add_comm _ _)
  rw [hsplit]
  congr 1
  · symm
    refine Finset.sum_nbij (fun s : Finset (Fin N) ↦ s.map emb) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.card_map,
        hs.2, and_true, Finset.mem_map, emb, Function.Embedding.coeFn_mk, not_exists, not_and]
      refine ⟨Finset.subset_univ _, fun x _ hx ↦ ?_⟩
      exact absurd hx (Fin.castSucc_ne_last x)
    · intro s₁ _ s₂ _ h
      exact Finset.map_injective emb h
    · intro s hs
      have hs' := Finset.mem_coe.mp hs
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard] at hs'
      refine ⟨s.preimage emb emb.injective.injOn, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        have hmap_eq : (s.preimage emb emb.injective.injOn).map emb = s := by
          ext x
          simp only [Finset.mem_map, Finset.mem_preimage, emb, Function.Embedding.coeFn_mk]
          refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ?_⟩
          have hx_ne : x ≠ last := fun h ↦ hs'.2 (h ▸ hx)
          obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hx_ne
          exact ⟨y, hx, rfl⟩
        rw [← Finset.card_map emb, hmap_eq]
        exact hs'.1.2
      · ext x
        simp only [Finset.mem_map, Finset.mem_preimage, emb, Function.Embedding.coeFn_mk]
        refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ?_⟩
        have hx_ne : x ≠ last := fun h ↦ hs'.2 (h ▸ hx)
        obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hx_ne
        exact ⟨y, hx, rfl⟩
    · intro s _
      rw [Finset.prod_map]
      rfl
  · symm
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun s : Finset (Fin N) ↦ insert last (s.map emb)) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      have hnot : last ∉ s.map emb := by
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro x _ hx
        exact absurd hx (Fin.castSucc_ne_last x)
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.card_insert_of_notMem hnot, Finset.card_map, hs.2, Finset.mem_insert, true_or,
        and_true]
      exact Finset.subset_univ _
    · intro s₁ _ s₂ _ h
      have hnot₁ : last ∉ s₁.map emb := by
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro x _ hx; exact absurd hx (Fin.castSucc_ne_last x)
      have hnot₂ : last ∉ s₂.map emb := by
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro x _ hx; exact absurd hx (Fin.castSucc_ne_last x)
      have herase := congrArg (fun t ↦ t.erase last) h
      rw [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at herase
      exact Finset.map_injective emb herase
    · intro s hs
      have hs' := Finset.mem_coe.mp hs
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard] at hs'
      refine ⟨(s.erase last).preimage emb emb.injective.injOn, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        have hmap_eq :
            ((s.erase last).preimage emb emb.injective.injOn).map emb = s.erase last := by
          ext x
          simp only [Finset.mem_map, Finset.mem_preimage, Finset.mem_erase, emb,
            Function.Embedding.coeFn_mk]
          refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun ⟨hne, hx⟩ ↦ ?_⟩
          obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
          exact ⟨y, ⟨hne, hx⟩, rfl⟩
        have hcard_er : (s.erase last).card = m := by
          rw [Finset.card_erase_of_mem hs'.2, hs'.1.2, Nat.add_sub_cancel]
        rw [← Finset.card_map emb, hmap_eq, hcard_er]
      · ext x
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase, emb,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro (rfl | ⟨y, ⟨_, hy⟩, rfl⟩)
          · exact hs'.2
          · exact hy
        · intro hx
          rcases eq_or_ne x last with rfl | hne
          · exact Or.inl rfl
          · obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
            exact Or.inr ⟨y, ⟨hne, hx⟩, rfl⟩
    · intro s _
      have hnot : last ∉ s.map emb := by
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro x _ hx; exact absurd hx (Fin.castSucc_ne_last x)
      rw [Finset.prod_insert hnot, Finset.prod_map]
      rfl

/-- **Alternating inclusion-exclusion remainder bound**: for `u_1, …, u_N ∈ [0, 1]`, the `M`-th
truncated alternating elementary symmetric expansion of `∏_{i=1}^N (1 - u_i)` differs from the
product by at most `e_{M+1}(u_1, …, u_N)`. -/
theorem abs_prod_one_sub_sub_altPartialSum_le {N : ℕ} (u : Fin N → ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) (M : ℕ) :
    |(∏ i : Fin N, (1 - u i)) - altPartialSum u M| ≤ elemSymm u (M + 1) := by
  induction N generalizing M with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, altPartialSum, elemSymm_zero_len u
      (Nat.succ_pos M)]
    rw [Finset.sum_range_succ', elemSymm_zero]
    have hrest : ∑ x ∈ Finset.range M, (-1 : ℝ) ^ (x + 1) * elemSymm u (x + 1) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [elemSymm_zero_len u (Nat.succ_pos x)]
    rw [hrest]
    simp
  | succ N ih =>
    rw [Fin.prod_univ_castSucc]
    let u' : Fin N → ℝ := Fin.init u
    have hu'0 : ∀ i, 0 ≤ u' i := fun i ↦ hu0 i.castSucc
    have hu'1 : ∀ i, u' i ≤ 1 := fun i ↦ hu1 i.castSucc
    cases M with
    | zero =>
      have hps : altPartialSum u 0 = 1 := by simp [altPartialSum, elemSymm_zero]
      have h0_init : elemSymm (Fin.init u) 0 = 1 := by simp [elemSymm]
      rw [hps, elemSymm_succ_succ]
      simp only [h0_init, mul_one]
      have hid : (∏ i : Fin N, (1 - u' i)) * (1 - u (Fin.last N)) - 1 =
          (1 - u (Fin.last N)) * ((∏ i : Fin N, (1 - u' i)) - altPartialSum u' 0) -
            u (Fin.last N) := by
        simp [altPartialSum, elemSymm_zero]; ring
      change |(∏ i : Fin N, (1 - u' i)) * (1 - u (Fin.last N)) - 1| ≤ _
      rw [hid]
      have h1 : |(1 - u (Fin.last N)) * ((∏ i : Fin N, (1 - u' i)) - altPartialSum u' 0)| ≤
          (1 - u (Fin.last N)) * elemSymm u' 1 := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hu1 _))]
        exact mul_le_mul_of_nonneg_left (ih u' hu'0 hu'1 0) (sub_nonneg.mpr (hu1 _))
      have h2 : (1 - u (Fin.last N)) * elemSymm u' 1 ≤ elemSymm u' 1 :=
        mul_le_of_le_one_left (Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun i _ ↦ hu'0 i)
          (by linarith [hu0 (Fin.last N)])
      calc |(1 - u (Fin.last N)) * ((∏ i : Fin N, (1 - u' i)) - altPartialSum u' 0) -
              u (Fin.last N)|
          ≤ |(1 - u (Fin.last N)) * ((∏ i : Fin N, (1 - u' i)) - altPartialSum u' 0)| +
              |u (Fin.last N)| := abs_sub _ _
        _ = |(1 - u (Fin.last N)) * ((∏ i : Fin N, (1 - u' i)) - altPartialSum u' 0)| +
              u (Fin.last N) := by rw [abs_of_nonneg (hu0 _)]
        _ ≤ elemSymm u' 1 + u (Fin.last N) := by linarith
    | succ M =>
      have hps_rec : altPartialSum u (M + 1) =
          altPartialSum u' (M + 1) - u (Fin.last N) * altPartialSum u' M := by
        unfold altPartialSum
        rw [Finset.sum_range_succ', elemSymm_succ_zero]
        simp only [pow_zero, one_mul, elemSymm_succ_succ]
        have hsum_split :
            (∑ x ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ (x + 1) * (elemSymm u' (x + 1) + u (Fin.last N) * elemSymm u' x)) =
            (∑ x ∈ Finset.range (M + 1), (-1 : ℝ) ^ (x + 1) * elemSymm u' (x + 1)) -
              u (Fin.last N) * ∑ x ∈ Finset.range (M + 1), (-1 : ℝ) ^ x * elemSymm u' x := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [pow_succ']
          ring
        rw [hsum_split]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul]
        dsimp only [u']
        ring
      rw [hps_rec, elemSymm_succ_succ]
      have hid : (∏ i : Fin N, (1 - u' i)) * (1 - u (Fin.last N)) -
          (altPartialSum u' (M + 1) - u (Fin.last N) * altPartialSum u' M) =
          (1 - u (Fin.last N)) * ((∏ i : Fin N, (1 - u' i)) - altPartialSum u' (M + 1)) +
            u (Fin.last N) * (altPartialSum u' M - altPartialSum u' (M + 1)) := by ring
      change |(∏ i : Fin N, (1 - u' i)) * (1 - u (Fin.last N)) -
          (altPartialSum u' (M + 1) - u (Fin.last N) * altPartialSum u' M)| ≤ _
      rw [hid]
      have h1 : |(1 - u (Fin.last N)) * ((∏ i : Fin N, (1 - u' i)) - altPartialSum u' (M + 1))| ≤
          elemSymm u' (M + 2) := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hu1 _))]
        calc (1 - u (Fin.last N)) * |(∏ i : Fin N, (1 - u' i)) - altPartialSum u' (M + 1)|
            ≤ 1 * elemSymm u' (M + 2) :=
              mul_le_mul (by linarith [hu0 (Fin.last N)]) (ih u' hu'0 hu'1 (M + 1))
                (abs_nonneg _) zero_le_one
          _ = elemSymm u' (M + 2) := one_mul _
      have h2 : |u (Fin.last N) * (altPartialSum u' M - altPartialSum u' (M + 1))| ≤
          u (Fin.last N) * elemSymm u' (M + 1) := by
        have hstep : altPartialSum u' M - altPartialSum u' (M + 1) =
            -((-1 : ℝ) ^ (M + 1) * elemSymm u' (M + 1)) := by
          have hsum_s : altPartialSum u' (M + 1) =
              altPartialSum u' M + (-1 : ℝ) ^ (M + 1) * elemSymm u' (M + 1) := by
            unfold altPartialSum
            exact Finset.sum_range_succ _ (M + 1)
          linarith
        have he_nn : 0 ≤ elemSymm u' (M + 1) :=
          Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun i _ ↦ hu'0 i
        rw [abs_mul, abs_of_nonneg (hu0 _), hstep, abs_neg, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_nonneg he_nn]
      calc |(1 - u (Fin.last N)) * ((∏ i : Fin N, (1 - u' i)) - altPartialSum u' (M + 1)) +
              u (Fin.last N) * (altPartialSum u' M - altPartialSum u' (M + 1))|
          ≤ |(1 - u (Fin.last N)) * ((∏ i : Fin N, (1 - u' i)) - altPartialSum u' (M + 1))| +
              |u (Fin.last N) * (altPartialSum u' M - altPartialSum u' (M + 1))| := abs_add_le _ _
        _ ≤ elemSymm u' (M + 2) + u (Fin.last N) * elemSymm u' (M + 1) := add_le_add h1 h2

end AlternatingInclusionExclusion

/-! ### Tilted external potential, Hamiltonian splitting, and conditional Gibbs identity -/

section TiltedPotential

variable {d : ℕ}

lemma measurable_hamiltonian {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) (N : ℕ) :
    Measurable (hamiltonian g V : (Fin N → Space d) → ℝ) := by
  rw [funext (hamiltonian_def g V)]
  exact (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    hg.continuous.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).add
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      hV.lsc.measurable.comp (measurable_pi_apply i)))

lemma potentialField_empiricalMeasure (g : Space d → ℝ) {N : ℕ}
    (Z : Fin N → Space d) (x : Space d) :
    potentialField g (empiricalMeasure Z) x =
      ((N : ℝ))⁻¹ * ∑ j : Fin N, g (x - Z j) := by
  by_cases hN : N = 0
  · subst hN; simp [potentialField_def, empiricalMeasure_def]
  · rw [potentialField_def, empiricalMeasure_def, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    congr 1
    have hint_sum : ∀ s : Finset (Fin N),
        Integrable (fun y : Space d ↦ g (x - y)) (∑ j ∈ s, Measure.dirac (Z j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [integrable_zero_measure]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (integrable_dirac (by norm_num)).add_measure ih
    have hsum : ∀ s : Finset (Fin N),
        (∫ y : Space d, g (x - y) ∂∑ j ∈ s, Measure.dirac (Z j)) =
          ∑ j ∈ s, g (x - Z j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          integral_add_measure (integrable_dirac (by norm_num)) (hint_sum s),
          integral_dirac, ih]
    exact hsum Finset.univ

/-- Rescaled external potential `Ṽ_{N,k}(x) = (N / (N - k)) V(x)` absorbing the extra
`k ∑_{a=1}^{N-k} V(Z_a)` external-potential weight when conditioning on `k` particles. -/
def tiltedPotential (V : Space d → ℝ) (N k : ℕ) (x : Space d) : ℝ :=
  ((N : ℝ) / ((N - k : ℕ) : ℝ)) * V x

/-- Definitional formula for `tiltedPotential`. -/
theorem tiltedPotential_def (V : Space d → ℝ) (N k : ℕ) (x : Space d) :
    tiltedPotential V N k x = ((N : ℝ) / ((N - k : ℕ) : ℝ)) * V x := rfl

/-- Rescaling `V` by `N / (N - k) ≥ 1` (`k < N`) preserves admissibility with the same
integrability threshold `α₀`. -/
lemma isAdmissiblePotential_tiltedPotential {V : Space d → ℝ} {α₀ : ℝ}
    (hV : IsAdmissiblePotential V α₀) {N k : ℕ} (hk : k < N) :
    IsAdmissiblePotential (tiltedPotential V N k) α₀ := by
  have hM_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < (N : ℝ) / ((N - k : ℕ) : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hc_ge1 : 1 ≤ (N : ℝ) / ((N - k : ℕ) : ℝ) := by
    rw [one_le_div hM_pos]
    exact Nat.cast_le.mpr (Nat.sub_le N k)
  refine
    { alpha_pos := hV.alpha_pos
      lsc := ?_
      coercive := ?_
      exp_integrable := ?_
      nonneg := fun x ↦ mul_nonneg hc_pos.le (hV.nonneg x)
      bddAbove_compact := fun K hK ↦ ?_ }
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    have hpre : (tiltedPotential V N k) ⁻¹' Set.Iic y =
        V ⁻¹' Set.Iic (y / ((N : ℝ) / ((N - k : ℕ) : ℝ))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, tiltedPotential, le_div_iff₀' hc_pos]
    rw [hpre]
    exact hV.lsc.isClosed_preimage _
  · refine tendsto_atTop_mono (fun x ↦ ?_) hV.coercive
    exact le_mul_of_one_le_left (hV.nonneg x) hc_ge1
  · refine hV.exp_integrable.mono'
      (Measurable.exp (measurable_const.mul (measurable_const.mul
        hV.lsc.measurable))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hle : V x ≤ tiltedPotential V N k x := le_mul_of_one_le_left (hV.nonneg x) hc_ge1
    nlinarith [hV.alpha_pos]
  · obtain ⟨B, hB⟩ := hV.bddAbove_compact K hK
    refine ⟨((N : ℝ) / ((N - k : ℕ) : ℝ)) * B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (hB ⟨x, hx, rfl⟩) hc_pos.le

/-- Identity relating `hamiltonian g (tiltedPotential V N k) Z` to `hamiltonian g V Z`. -/
lemma hamiltonian_tiltedPotential_eq {g V : Space d → ℝ} {N k : ℕ} (hk : k < N)
    (Z : Fin (N - k) → Space d) :
    hamiltonian g (tiltedPotential V N k) Z =
      hamiltonian g V Z + (k : ℝ) * ∑ a : Fin (N - k), V (Z a) := by
  have hM_ne : ((N - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_cast : (N : ℝ) = ((N - k : ℕ) : ℝ) + (k : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hk.le).symm
  rw [hamiltonian_def, hamiltonian_def]
  simp only [tiltedPotential]
  rw [← Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ hM_ne, hN_cast]
  ring

/-- Exact algebraic splitting of `ℋ_N(splitConfig hk X Z)` into prefix self-interaction, prefix
external potential `N ∑ V(X_i)`, suffix Hamiltonian `ℋ_{N-k}^{Ṽ_{N,k}}(Z)`, and cross-interaction
`2 (N - k) ∑_{i=1}^k h^{emp_{N-k}(Z)}(X_i)` when `k < N`. -/
lemma hamiltonian_split_prefix {g V : Space d → ℝ} (hg : IsWeaklyInteracting g)
    {N k : ℕ} (hk : k < N) (X : Fin k → Space d) (Z : Fin (N - k) → Space d) :
    hamiltonian g V (splitConfig hk.le X Z) =
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
      (N : ℝ) * (∑ i : Fin k, V (X i)) +
      hamiltonian g (tiltedPotential V N k) Z +
      2 * ((N - k : ℕ) : ℝ) *
        ∑ i : Fin k, potentialField g (empiricalMeasure Z) (X i) := by
  have hM : 1 ≤ N - k := by omega
  have hM_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr hM
  let e : Fin N ≃ Fin k ⊕ Fin (N - k) := (finCongr (Nat.add_sub_of_le hk.le)).symm.trans
    finSumFinEquiv.symm
  have hsplit_apply : ∀ u : Fin N,
      splitConfig hk.le X Z u = Sum.elim X Z (e u) := by
    intro u
    rw [splitConfig_def]
    simp only [e, Equiv.trans_apply, Function.comp_apply]
    generalize (finCongr (Nat.add_sub_of_le hk.le)).symm u = w
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) w <;> simp [Fin.append, finSumFinEquiv]
  have hV_sum : (∑ u : Fin N, V (splitConfig hk.le X Z u)) =
      (∑ i : Fin k, V (X i)) + ∑ a : Fin (N - k), V (Z a) := by
    simp_rw [hsplit_apply]
    rw [Equiv.sum_comp e (fun s ↦ V (Sum.elim X Z s)), Fintype.sum_sum_type]
    rfl
  have hg_sum :
      (∑ u : Fin N, ∑ v ∈ Finset.univ.erase u,
        g (splitConfig hk.le X Z u - splitConfig hk.le X Z v)) =
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
      (∑ a : Fin (N - k), ∑ b ∈ Finset.univ.erase a, g (Z a - Z b)) +
      2 * ∑ i : Fin k, ∑ a : Fin (N - k), g (X i - Z a) := by
    have herase : ∀ u : Fin N,
        (∑ v ∈ Finset.univ.erase u, g (splitConfig hk.le X Z u - splitConfig hk.le X Z v)) =
        (∑ v : Fin N, g (splitConfig hk.le X Z u - splitConfig hk.le X Z v)) - g 0 := by
      intro u
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), sub_self]
      ring
    simp_rw [herase, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have htot :
        (∑ u : Fin N, ∑ v : Fin N, g (splitConfig hk.le X Z u - splitConfig hk.le X Z v)) =
        (∑ i : Fin k, ∑ j : Fin k, g (X i - X j)) +
        (∑ a : Fin (N - k), ∑ b : Fin (N - k), g (Z a - Z b)) +
        2 * ∑ i : Fin k, ∑ a : Fin (N - k), g (X i - Z a) := by
      simp_rw [hsplit_apply]
      rw [Equiv.sum_comp e (fun s ↦ ∑ v : Fin N, g (Sum.elim X Z s - Sum.elim X Z (e v)))]
      have hinner : ∀ s : Fin k ⊕ Fin (N - k),
          (∑ v : Fin N, g (Sum.elim X Z s - Sum.elim X Z (e v))) =
          (∑ j : Fin k, g (Sum.elim X Z s - X j)) +
            ∑ b : Fin (N - k), g (Sum.elim X Z s - Z b) := by
        intro s
        rw [Equiv.sum_comp e (fun t ↦ g (Sum.elim X Z s - Sum.elim X Z t)), Fintype.sum_sum_type]
        rfl
      simp_rw [hinner, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
      have hsymm_cross : (∑ a : Fin (N - k), ∑ j : Fin k, g (Z a - X j)) =
          ∑ i : Fin k, ∑ a : Fin (N - k), g (X i - Z a) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        have h := hg.even (X i - Z a)
        simpa [neg_sub] using h
      rw [hsymm_cross]
      ring
    have herase_k :
        (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) =
        (∑ i : Fin k, ∑ j : Fin k, g (X i - X j)) - (k : ℝ) * g 0 := by
      have h1 : ∀ i : Fin k,
          (∑ j ∈ Finset.univ.erase i, g (X i - X j)) =
          (∑ j : Fin k, g (X i - X j)) - g 0 := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self]; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have herase_M :
        (∑ a : Fin (N - k), ∑ b ∈ Finset.univ.erase a, g (Z a - Z b)) =
        (∑ a : Fin (N - k), ∑ b : Fin (N - k), g (Z a - Z b)) - ((N - k : ℕ) : ℝ) * g 0 := by
      have h1 : ∀ a : Fin (N - k),
          (∑ b ∈ Finset.univ.erase a, g (Z a - Z b)) =
          (∑ b : Fin (N - k), g (Z a - Z b)) - g 0 := fun a ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), sub_self]; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [htot, herase_k, herase_M]
    have hN_cast : (N : ℝ) = (k : ℝ) + ((N - k : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_sub_of_le hk.le).symm
    rw [hN_cast]
    ring
  have hpot_sum :
      2 * ((N - k : ℕ) : ℝ) * ∑ i : Fin k, potentialField g (empiricalMeasure Z) (X i) =
      2 * ∑ i : Fin k, ∑ a : Fin (N - k), g (X i - Z a) := by
    simp_rw [potentialField_empiricalMeasure g Z]
    rw [← Finset.mul_sum, mul_assoc, ← mul_assoc ((N - k : ℕ) : ℝ),
      mul_inv_cancel₀ hM_pos.ne', one_mul]
  rw [hamiltonian_tiltedPotential_eq hk Z, hamiltonian_def, hamiltonian_def, hg_sum, hV_sum,
    hpot_sum]
  have hN_cast : (N : ℝ) = (k : ℝ) + ((N - k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hk.le).symm
  rw [hN_cast]
  ring

/-- **Section 6 Step 1 (`\label{eq:corrfunc}`)**: expresses `localPointProcessCorrelation` of
the `N`-particle Gibbs density in terms of the `(N - k)`-particle Gibbs expectation under
`Ṽ_{N,k}` of `exp(-2 (N - k) β ∑_{i=1}^k h^{emp_{N-k}}(x_i))`. -/
lemma localPointProcessCorrelation_eq_gibbsExpectation {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {N k : ℕ} (hk : k < N) {β : ℝ} (hβ : 0 < β) (hθM : α₀ < ((N - k : ℕ) : ℝ) * β)
    (xStar : Space d) (Y : Fin k → Space d) :
    let X : Fin k → Space d := fun i ↦ xStar + (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ))) • Y i
    let C_Nk : ℝ := ((N.factorial / (N - k).factorial : ℕ) : ℝ) * ((N : ℝ) ^ k)⁻¹
    let V_tilde : Space d → ℝ := tiltedPotential V N k
    localPointProcessCorrelation d N xStar
        (fun W ↦ Real.exp (-β * hamiltonian g V W) / partitionFunction g V N β) k Y =
      C_Nk * (partitionFunction g V_tilde (N - k) β / partitionFunction g V N β) *
        Real.exp (-β * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
          (N : ℝ) * ∑ i : Fin k, V (X i))) *
        ∫ Z : Fin (N - k) → Space d,
          Real.exp (-2 * ((N - k : ℕ) : ℝ) * β *
            ∑ i : Fin k, potentialField g (empiricalMeasure Z) (X i))
          ∂gibbsMeasure g V_tilde (N - k) β := by
  dsimp only
  have hM : 1 ≤ N - k := by omega
  have hV_tilde := isAdmissiblePotential_tiltedPotential hV hk
  have hZM_pos : 0 < partitionFunction g (tiltedPotential V N k) (N - k) β :=
    partitionFunction_pos hg hV_tilde hβ hθM.le
  rw [localPointProcessCorrelation_def]
  simp only [hk.le, ↓reduceDIte]
  set X : Fin k → Space d := fun i ↦ xStar + (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ))) • Y i
  set C_Nk : ℝ := ((N.factorial / (N - k).factorial : ℕ) : ℝ) * ((N : ℝ) ^ k)⁻¹
  set V_tilde : Space d → ℝ := tiltedPotential V N k
  have h_gibbs_int :
      (∫ Z : Fin (N - k) → Space d,
        Real.exp (-2 * ((N - k : ℕ) : ℝ) * β *
          ∑ i : Fin k, potentialField g (empiricalMeasure Z) (X i))
        ∂gibbsMeasure g V_tilde (N - k) β) =
      (partitionFunction g V_tilde (N - k) β)⁻¹ *
        ∫ Z : Fin (N - k) → Space d,
          Real.exp (-β * hamiltonian g V_tilde Z) *
            Real.exp (-2 * ((N - k : ℕ) : ℝ) * β *
              ∑ i : Fin k, potentialField g (empiricalMeasure Z) (X i))
          ∂Measure.pi (fun _ ↦ volume) := by
    let q : (Fin (N - k) → Space d) → ℝ≥0 := fun Z ↦
      ⟨Real.exp (-β * hamiltonian g V_tilde Z) / partitionFunction g V_tilde (N - k) β,
        div_nonneg (Real.exp_pos _).le hZM_pos.le⟩
    have hq_meas : Measurable q :=
      ((Measurable.exp (measurable_const.mul
        (measurable_hamiltonian hg hV_tilde (N - k)))).div_const _).subtype_mk
    have hgb_eq : gibbsMeasure g V_tilde (N - k) β =
        (Measure.pi (fun _ : Fin (N - k) ↦ (volume : Measure (Space d)))).withDensity
          fun Z ↦ (q Z : ℝ≥0∞) := by
      rw [gibbsMeasure_def]
      congr 1 with Z
      exact ENNReal.ofReal_eq_coe_nnreal (q Z).2
    rw [hgb_eq, integral_withDensity_eq_integral_smul hq_meas, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun Z ↦ ?_)
    change (q Z).1 * _ = _
    dsimp only [q]
    ring
  rw [h_gibbs_int]
  have hZ_cancel :
      (partitionFunction g V_tilde (N - k) β / partitionFunction g V N β) *
        (partitionFunction g V_tilde (N - k) β)⁻¹ = (partitionFunction g V N β)⁻¹ := by
    field_simp [hZM_pos.ne']
  calc C_Nk *
        ∫ Z : Fin (N - k) → Space d,
          Real.exp (-β * hamiltonian g V (splitConfig hk.le X Z)) / partitionFunction g V N β
          ∂Measure.pi (fun _ ↦ volume)
      = C_Nk * ((partitionFunction g V N β)⁻¹ *
          ∫ Z : Fin (N - k) → Space d,
            Real.exp (-β * hamiltonian g V (splitConfig hk.le X Z))
            ∂Measure.pi (fun _ ↦ volume)) := by
        simp_rw [div_eq_mul_inv, mul_comm _ ((partitionFunction g V N β)⁻¹), integral_const_mul]
    _ = C_Nk * ((partitionFunction g V_tilde (N - k) β / partitionFunction g V N β) *
          (partitionFunction g V_tilde (N - k) β)⁻¹ *
          Real.exp (-β * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
            (N : ℝ) * ∑ i : Fin k, V (X i))) *
          ∫ Z : Fin (N - k) → Space d,
            Real.exp (-β * hamiltonian g V_tilde Z) *
              Real.exp (-2 * ((N - k : ℕ) : ℝ) * β *
                ∑ i : Fin k, potentialField g (empiricalMeasure Z) (X i))
            ∂Measure.pi (fun _ ↦ volume)) := by
        rw [hZ_cancel, mul_assoc ((partitionFunction g V N β)⁻¹), ← integral_const_mul]
        congr 1
        simp_rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun Z ↦ ?_)
        dsimp only [V_tilde]
        rw [hamiltonian_split_prefix hg hk X Z, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
    _ = _ := by ring

/-- Quantitative `L^1` proximity `‖μ_{(N-k)β}^{Ṽ_{N,k}} - μ_{Nβ}^V‖_{L^1} ≤ 4 √(k β g(0))`
between the tilted `(N - k)`-particle thermal equilibrium density and the `N`-particle
thermal equilibrium density (`1 ≤ k < N`, `0 < β`, `α₀ < (N - k) β`). -/
lemma thermalDensity_tilted_L1_sub_le {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {N k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) {β : ℝ} (hβ : 0 < β)
    (hθM : α₀ < ((N - k : ℕ) : ℝ) * β)
    (hθN : α₀ < (N : ℝ) * β) :
    (∫ x : Space d,
      |thermalDensity hg (isAdmissiblePotential_tiltedPotential hV hk) hθM x -
        thermalDensity hg hV hθN x| ∂volume) ≤
      4 * Real.sqrt ((k : ℝ) * β * g 0) := by
  have hV_tilde := isAdmissiblePotential_tiltedPotential hV hk
  set θ_M : ℝ := ((N - k : ℕ) : ℝ) * β
  set θ_N : ℝ := (N : ℝ) * β
  have hθM_pos : 0 < θ_M := lt_trans hV.alpha_pos hθM
  have hθN_pos : 0 < θ_N := lt_trans hV.alpha_pos hθN
  set μ_M : ProbabilityMeasure (Space d) := thermalEquilibriumMeasure hg hV_tilde hθM
  set μ_N : ProbabilityMeasure (Space d) := thermalEquilibriumMeasure hg hV hθN
  set ρ_M : Space d → ℝ := thermalDensity hg hV_tilde hθM
  set ρ_N : Space d → ℝ := thermalDensity hg hV hθN
  set L_M : ℝ := thermalNormalization hg hV_tilde hθM
  set L_N : ℝ := thermalNormalization hg hV hθN
  have hLM_pos : 0 < L_M := thermalNormalization_pos hg hV_tilde hθM
  have hLN_pos : 0 < L_N := thermalNormalization_pos hg hV hθN
  let q_M : Space d → ℝ≥0 := fun x ↦ ⟨ρ_M x, (thermalDensity_pos hg hV_tilde hθM x).le⟩
  let q_N : Space d → ℝ≥0 := fun x ↦ ⟨ρ_N x, (thermalDensity_pos hg hV hθN x).le⟩
  have hqM_meas : Measurable q_M := (measurable_thermalDensity hg hV_tilde hθM).subtype_mk
  have hqN_meas : Measurable q_N := (measurable_thermalDensity hg hV hθN).subtype_mk
  have hμM_eq : (μ_M : Measure (Space d)) = volume.withDensity fun x ↦ ENNReal.ofReal (ρ_M x) :=
    thermalEquilibriumMeasure_eq_withDensity hg hV_tilde hθM
  have hμN_eq : (μ_N : Measure (Space d)) = volume.withDensity fun x ↦ ENNReal.ofReal (ρ_N x) :=
    thermalEquilibriumMeasure_eq_withDensity hg hV hθN
  have hμM_nn : (μ_M : Measure (Space d)) = volume.withDensity fun x ↦ (q_M x : ℝ≥0∞) := by
    rw [hμM_eq]; congr 1 with x; exact ENNReal.ofReal_eq_coe_nnreal (q_M x).2
  have hμN_nn : (μ_N : Measure (Space d)) = volume.withDensity fun x ↦ (q_N x : ℝ≥0∞) := by
    rw [hμN_eq]; congr 1 with x; exact ENNReal.ofReal_eq_coe_nnreal (q_N x).2
  have hμM_ac_vol : (μ_M : Measure (Space d)) ≪ volume :=
    hμM_eq ▸ withDensity_absolutelyContinuous _ _
  have hμN_ac_vol : (μ_N : Measure (Space d)) ≪ volume :=
    hμN_eq ▸ withDensity_absolutelyContinuous _ _
  have hvol_ac_μN : volume ≪ (μ_N : Measure (Space d)) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
    rw [hμN_eq, withDensity_apply _ hs,
      lintegral_eq_zero_iff (measurable_thermalDensity hg hV hθN).ennreal_ofReal] at hμs
    have hae : ∀ᵐ x ∂volume.restrict s, False := by
      filter_upwards [hμs] with x hx
      exact (ENNReal.ofReal_pos.mpr (thermalDensity_pos hg hV hθN x)).ne' hx
    rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae
  have hμM_ac_μN : (μ_M : Measure (Space d)) ≪ (μ_N : Measure (Space d)) :=
    hμM_ac_vol.trans hvol_ac_μN
  have hrn_M : (μ_M : Measure (Space d)).rnDeriv volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (ρ_M x) :=
    hμM_eq ▸ Measure.rnDeriv_withDensity₀ volume
      (measurable_thermalDensity hg hV_tilde hθM).ennreal_ofReal.aemeasurable
  have hrn_N : (μ_N : Measure (Space d)).rnDeriv volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (ρ_N x) :=
    hμN_eq ▸ Measure.rnDeriv_withDensity₀ volume
      (measurable_thermalDensity hg hV hθN).ennreal_ofReal.aemeasurable
  have hllr_MN :
      llr (μ_M : Measure (Space d)) (μ_N : Measure (Space d)) =ᵐ[(μ_M : Measure (Space d))]
      fun x ↦ Real.log (ρ_M x) - Real.log (ρ_N x) := by
    filter_upwards [hμM_ac_vol.ae_le (Measure.rnDeriv_mul_rnDeriv (ν := (μ_N : Measure (Space d)))
      hμM_ac_μN).symm, hμM_ac_vol.ae_le hrn_M, hμM_ac_vol.ae_le hrn_N] with x hmul hM_x hN_x
    dsimp only [Pi.mul_apply] at hmul
    rw [hM_x, hN_x] at hmul
    have hN_ne : ENNReal.ofReal (ρ_N x) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (thermalDensity_pos hg hV hθN x)).ne'
    have hN_top : ENNReal.ofReal (ρ_N x) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hrn_eq : (μ_M : Measure (Space d)).rnDeriv (μ_N : Measure (Space d)) x =
        ENNReal.ofReal (ρ_M x) / ENNReal.ofReal (ρ_N x) := by
      rw [hmul, ENNReal.mul_div_cancel_right hN_ne hN_top]
    rw [llr_def]
    dsimp only
    rw [hrn_eq, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (thermalDensity_pos hg hV_tilde hθM x).le,
      ENNReal.toReal_ofReal (thermalDensity_pos hg hV hθN x).le,
      Real.log_div (thermalDensity_pos hg hV_tilde hθM x).ne'
        (thermalDensity_pos hg hV hθN x).ne']
  have hθ_tilt_eq : ∀ x : Space d, θ_M * tiltedPotential V N k x = θ_N * V x := by
    intro x
    have hM_ne : ((N - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [θ_M, θ_N, tiltedPotential]
    field_simp [hM_ne]
  have hlog_ρM : ∀ x : Space d, Real.log (ρ_M x) =
      -Real.log L_M - θ_M * (2 * potentialField g (μ_M : Measure (Space d)) x) - θ_N * V x := by
    intro x
    dsimp only [ρ_M, L_M, μ_M]
    rw [thermalDensity_def, Real.log_mul (inv_ne_zero hLM_pos.ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]
    have h1 : θ_M * (2 * potentialField g (thermalEquilibriumMeasure hg hV_tilde hθM :
        Measure (Space d)) x + tiltedPotential V N k x) =
        θ_M * (2 * potentialField g (thermalEquilibriumMeasure hg hV_tilde hθM :
          Measure (Space d)) x) + θ_N * V x := by
      rw [mul_add, hθ_tilt_eq x]
    rw [neg_mul, h1]; ring
  have hlog_ρN : ∀ x : Space d, Real.log (ρ_N x) =
      -Real.log L_N - θ_N * (2 * potentialField g (μ_N : Measure (Space d)) x) - θ_N * V x := by
    intro x
    dsimp only [ρ_N, L_N, μ_N]
    rw [thermalDensity_def, Real.log_mul (inv_ne_zero hLN_pos.ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]
    ring
  have hV_int_M : Integrable V (μ_M : Measure (Space d)) := by
    have ht := thermalEquilibriumMeasure_integrable_potential hg hV_tilde hθM
    have hc_pos : 0 < (N : ℝ) / ((N - k : ℕ) : ℝ) := by
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hrew : V = fun x ↦ ((N : ℝ) / ((N - k : ℕ) : ℝ))⁻¹ * tiltedPotential V N k x := by
      ext x; dsimp only [tiltedPotential]; rw [inv_mul_cancel_left₀ hc_pos.ne']
    rw [hrew]
    exact ht.const_mul _
  have hpotM_int_M : Integrable (potentialField g (μ_M : Measure (Space d)))
      (μ_M : Measure (Space d)) :=
    Integrable.of_bound (((hg.continuous.comp
      (continuous_fst.sub
        continuous_snd)).stronglyMeasurable.integral_prod_right').measurable.aestronglyMeasurable)
      (g 0) (ae_of_all _ fun x ↦ by
        rw [potentialField_def, Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg fun _ ↦ hg.nonneg _)]
        calc ∫ y, g (x - y) ∂(μ_M : Measure (Space d))
            ≤ ∫ _, g 0 ∂(μ_M : Measure (Space d)) :=
              integral_mono (Integrable.of_bound
                (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
                (g 0) (ae_of_all _ fun y ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _))
                (integrable_const _) fun y ↦ hg.le_zero _
          _ = g 0 := by simp)
  have hpotN_int_M : Integrable (potentialField g (μ_N : Measure (Space d)))
      (μ_M : Measure (Space d)) :=
    Integrable.of_bound (((hg.continuous.comp
      (continuous_fst.sub
        continuous_snd)).stronglyMeasurable.integral_prod_right').measurable.aestronglyMeasurable)
      (g 0) (ae_of_all _ fun x ↦ by
        rw [potentialField_def, Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg fun _ ↦ hg.nonneg _)]
        calc ∫ y, g (x - y) ∂(μ_N : Measure (Space d))
            ≤ ∫ _, g 0 ∂(μ_N : Measure (Space d)) :=
              integral_mono (Integrable.of_bound
                (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
                (g 0) (ae_of_all _ fun y ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _))
                (integrable_const _) fun y ↦ hg.le_zero _
          _ = g 0 := by simp)
  have hlogM_int : Integrable (fun x ↦ Real.log (ρ_M x)) (μ_M : Measure (Space d)) := by
    simp_rw [hlog_ρM]
    exact ((integrable_const _).sub ((hpotM_int_M.const_mul 2).const_mul θ_M)).sub
      (hV_int_M.const_mul θ_N)
  have hlogN_int : Integrable (fun x ↦ Real.log (ρ_N x)) (μ_M : Measure (Space d)) := by
    simp_rw [hlog_ρN]
    exact ((integrable_const _).sub ((hpotN_int_M.const_mul 2).const_mul θ_N)).sub
      (hV_int_M.const_mul θ_N)
  have hllr_int : Integrable (llr (μ_M : Measure (Space d)) (μ_N : Measure (Space d)))
      (μ_M : Measure (Space d)) :=
    (integrable_congr hllr_MN).mpr (hlogM_int.sub hlogN_int)
  have hkl_ne_top : klDiv (μ_M : Measure (Space d)) (μ_N : Measure (Space d)) ≠ ⊤ :=
    klDiv_ne_top_iff.mpr ⟨hμM_ac_μN, hllr_int⟩
  have hkl_toReal :
      (klDiv (μ_M : Measure (Space d)) (μ_N : Measure (Space d))).toReal =
      (∫ x, Real.log (ρ_M x) ∂(μ_M : Measure (Space d))) -
        ∫ x, Real.log (ρ_N x) ∂(μ_M : Measure (Space d)) := by
    rw [toReal_klDiv hμM_ac_μN hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
      integral_congr_ae hllr_MN, integral_sub hlogM_int hlogN_int]
  have hentM_lt : boltzmannEntropy (μ_M : Measure (Space d)) < ⊤ := by
    refine (boltzmannEntropy_lt_top_iff (μ_M : Measure (Space d))).mpr ⟨hμM_ac_vol, ?_⟩
    have h_with : Integrable (fun x ↦ ρ_M x * Real.log (ρ_M x)) volume := by
      have h_iff := (integrable_withDensity_iff (f := fun x ↦ (q_M x : ℝ≥0∞))
        hqM_meas.coe_nnreal_ennreal (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)).mp
        (hμM_nn ▸ hlogM_int)
      refine h_iff.congr (ae_of_all _ fun x ↦ ?_)
      change Real.log (ρ_M x) * (q_M x).1 = ρ_M x * Real.log (ρ_M x)
      dsimp only [q_M]
      ring
    refine h_with.congr ?_
    filter_upwards [hrn_M] with x hx
    rw [hx, ENNReal.toReal_ofReal (thermalDensity_pos hg hV_tilde hθM x).le]
  have hentM_eq : (boltzmannEntropy (μ_M : Measure (Space d))).toReal =
      ∫ x, Real.log (ρ_M x) ∂(μ_M : Measure (Space d)) := by
    rw [boltzmannEntropy_eq_integral_of_lt_top hentM_lt]
    have h1 : (∫ x, ((μ_M : Measure (Space d)).rnDeriv volume x).toReal *
        Real.log ((μ_M : Measure (Space d)).rnDeriv volume x).toReal ∂volume) =
        ∫ x, ρ_M x * Real.log (ρ_M x) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hrn_M] with x hx
      rw [hx, ENNReal.toReal_ofReal (thermalDensity_pos hg hV_tilde hθM x).le]
    rw [h1, hμM_nn, integral_withDensity_eq_integral_smul hqM_meas]
    rfl
  have hV_int_N : Integrable V (μ_N : Measure (Space d)) :=
    thermalEquilibriumMeasure_integrable_potential hg hV hθN
  have hpotN_int_N : Integrable (potentialField g (μ_N : Measure (Space d)))
      (μ_N : Measure (Space d)) :=
    Integrable.of_bound (((hg.continuous.comp
      (continuous_fst.sub
        continuous_snd)).stronglyMeasurable.integral_prod_right').measurable.aestronglyMeasurable)
      (g 0) (ae_of_all _ fun x ↦ by
        rw [potentialField_def, Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg fun _ ↦ hg.nonneg _)]
        calc ∫ y, g (x - y) ∂(μ_N : Measure (Space d))
            ≤ ∫ _, g 0 ∂(μ_N : Measure (Space d)) :=
              integral_mono (Integrable.of_bound
                (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
                (g 0) (ae_of_all _ fun y ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _))
                (integrable_const _) fun y ↦ hg.le_zero _
          _ = g 0 := by simp)
  have hlogN_int_N : Integrable (fun x ↦ Real.log (ρ_N x)) (μ_N : Measure (Space d)) := by
    simp_rw [hlog_ρN]
    exact ((integrable_const _).sub ((hpotN_int_N.const_mul 2).const_mul θ_N)).sub
      (hV_int_N.const_mul θ_N)
  have hentN_lt : boltzmannEntropy (μ_N : Measure (Space d)) < ⊤ := by
    refine (boltzmannEntropy_lt_top_iff (μ_N : Measure (Space d))).mpr ⟨hμN_ac_vol, ?_⟩
    have h_with : Integrable (fun x ↦ ρ_N x * Real.log (ρ_N x)) volume := by
      have h_iff := (integrable_withDensity_iff (f := fun x ↦ (q_N x : ℝ≥0∞))
        hqN_meas.coe_nnreal_ennreal (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)).mp
        (hμN_nn ▸ hlogN_int_N)
      refine h_iff.congr (ae_of_all _ fun x ↦ ?_)
      change Real.log (ρ_N x) * (q_N x).1 = ρ_N x * Real.log (ρ_N x)
      dsimp only [q_N]
      ring
    refine h_with.congr ?_
    filter_upwards [hrn_N] with x hx
    rw [hx, ENNReal.toReal_ofReal (thermalDensity_pos hg hV hθN x).le]
  have hentN_eq : (boltzmannEntropy (μ_N : Measure (Space d))).toReal =
      ∫ x, Real.log (ρ_N x) ∂(μ_N : Measure (Space d)) := by
    rw [boltzmannEntropy_eq_integral_of_lt_top hentN_lt]
    have h1 : (∫ x, ((μ_N : Measure (Space d)).rnDeriv volume x).toReal *
        Real.log ((μ_N : Measure (Space d)).rnDeriv volume x).toReal ∂volume) =
        ∫ x, ρ_N x * Real.log (ρ_N x) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hrn_N] with x hx
      rw [hx, ENNReal.toReal_ofReal (thermalDensity_pos hg hV hθN x).le]
    rw [h1, hμN_nn, integral_withDensity_eq_integral_smul hqN_meas]
    rfl
  have hg_prod_int : ∀ (ν₁ ν₂ : Measure (Space d)) [IsProbabilityMeasure ν₁]
      [IsProbabilityMeasure ν₂], Integrable (fun p : Space d × Space d ↦ g (p.1 - p.2))
      (ν₁.prod ν₂) := fun ν₁ ν₂ _ _ ↦
    Integrable.of_bound
      (hg.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (g 0) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _)
  have hcross_eq : (∫ x, potentialField g (μ_N : Measure (Space d)) x ∂(μ_M : Measure (Space d))) =
      ∫ p : Space d × Space d, g (p.1 - p.2) ∂((μ_M : Measure (Space d)).prod
        (μ_N : Measure (Space d))) := by
    simp_rw [potentialField_def]
    rw [integral_prod _ (hg_prod_int _ _)]
  have hselfN_eq : (∫ x, potentialField g (μ_N : Measure (Space d)) x ∂(μ_N : Measure (Space d))) =
      interactionEnergy g (μ_N : Measure (Space d)) := by
    simp_rw [potentialField_def, interactionEnergy_def]
    rw [integral_prod _ (hg_prod_int _ _)]
  have hent_ne_bot : ∀ ν : Measure (Space d), boltzmannEntropy ν ≠ ⊥ := fun ν ↦ by
    classical
    rw [boltzmannEntropy_def]; split_ifs
    · exact EReal.coe_ne_bot _
    · intro h; cases h
  have hV_int_N_tilde : Integrable (tiltedPotential V N k) (μ_N : Measure (Space d)) := by
    change Integrable (fun x ↦ ((N : ℝ) / ((N - k : ℕ) : ℝ)) * V x) (μ_N : Measure (Space d))
    exact hV_int_N.const_mul _
  have hmin_M :=
    thermalEquilibriumMeasure_isMin hg hV_tilde hθM μ_N hV_int_N_tilde
  have hEM_real : (thermalEnergy g (tiltedPotential V N k) θ_M (μ_M : Measure (Space d))).toReal ≤
      (thermalEnergy g (tiltedPotential V N k) θ_M (μ_N : Measure (Space d))).toReal := by
    have hN_ne_top : thermalEnergy g (tiltedPotential V N k) θ_M (μ_N : Measure (Space d)) ≠ ⊤ := by
      rw [thermalEnergy_def]
      have h1 : boltzmannEntropy (μ_N : Measure (Space d)) =
          ((boltzmannEntropy (μ_N : Measure (Space d))).toReal : EReal) :=
        (EReal.coe_toReal hentN_lt.ne (hent_ne_bot _)).symm
      rw [h1, ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.coe_ne_top _
    exact EReal.toReal_le_toReal hmin_M (by
      rw [thermalEnergy_def]
      have h1 : boltzmannEntropy (μ_M : Measure (Space d)) =
          ((boltzmannEntropy (μ_M : Measure (Space d))).toReal : EReal) :=
        (EReal.coe_toReal hentM_lt.ne (hent_ne_bot _)).symm
      rw [h1, ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.coe_ne_bot _) hN_ne_top
  have hEM_expand :
      θ_M * (thermalEnergy g (tiltedPotential V N k) θ_M (μ_M : Measure (Space d))).toReal =
      θ_M * interactionEnergy g (μ_M : Measure (Space d)) +
        θ_N * (∫ x, V x ∂(μ_M : Measure (Space d))) +
        (boltzmannEntropy (μ_M : Measure (Space d))).toReal := by
    rw [thermalEnergy_def, meanFieldEnergy_def]
    have h1 : boltzmannEntropy (μ_M : Measure (Space d)) =
        ((boltzmannEntropy (μ_M : Measure (Space d))).toReal : EReal) :=
      (EReal.coe_toReal hentM_lt.ne (hent_ne_bot _)).symm
    rw [h1, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
    have hV_tilt_int : (∫ x, tiltedPotential V N k x ∂(μ_M : Measure (Space d))) =
        ((N : ℝ) / ((N - k : ℕ) : ℝ)) * ∫ x, V x ∂(μ_M : Measure (Space d)) := by
      simp_rw [tiltedPotential]
      exact integral_const_mul _ _
    rw [hV_tilt_int]
    have hM_ne : ((N - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [θ_M, θ_N]
    field_simp [hM_ne]
    rw [EReal.toReal_coe]
  have hEN_expand :
      θ_M * (thermalEnergy g (tiltedPotential V N k) θ_M (μ_N : Measure (Space d))).toReal =
      θ_M * interactionEnergy g (μ_N : Measure (Space d)) +
        θ_N * (∫ x, V x ∂(μ_N : Measure (Space d))) +
        (boltzmannEntropy (μ_N : Measure (Space d))).toReal := by
    rw [thermalEnergy_def, meanFieldEnergy_def]
    have h1 : boltzmannEntropy (μ_N : Measure (Space d)) =
        ((boltzmannEntropy (μ_N : Measure (Space d))).toReal : EReal) :=
      (EReal.coe_toReal hentN_lt.ne (hent_ne_bot _)).symm
    rw [h1, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
    have hV_tilt_int : (∫ x, tiltedPotential V N k x ∂(μ_N : Measure (Space d))) =
        ((N : ℝ) / ((N - k : ℕ) : ℝ)) * ∫ x, V x ∂(μ_N : Measure (Space d)) := by
      simp_rw [tiltedPotential]
      exact integral_const_mul _ _
    rw [hV_tilt_int]
    have hM_ne : ((N - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [θ_M, θ_N]
    field_simp [hM_ne]
    rw [EReal.toReal_coe]
  have hopt_ineq :
      θ_M * interactionEnergy g (μ_M : Measure (Space d)) +
        θ_N * (∫ x, V x ∂(μ_M : Measure (Space d))) +
        (boltzmannEntropy (μ_M : Measure (Space d))).toReal ≤
      θ_M * interactionEnergy g (μ_N : Measure (Space d)) +
        θ_N * (∫ x, V x ∂(μ_N : Measure (Space d))) +
        (boltzmannEntropy (μ_N : Measure (Space d))).toReal := by
    rw [← hEM_expand, ← hEN_expand]
    exact mul_le_mul_of_nonneg_left hEM_real hθM_pos.le
  have hint_logN_M :
      (∫ x, Real.log (ρ_N x) ∂(μ_M : Measure (Space d))) =
      -Real.log L_N - 2 * θ_N *
        (∫ p : Space d × Space d, g (p.1 - p.2) ∂((μ_M : Measure (Space d)).prod
          (μ_N : Measure (Space d)))) -
        θ_N * ∫ x, V x ∂(μ_M : Measure (Space d)) := by
    simp_rw [hlog_ρN]
    rw [integral_sub
        (f := fun x ↦ -Real.log L_N - θ_N * (2 * potentialField g (μ_N : Measure (Space d)) x))
        (g := fun x ↦ θ_N * V x)
        ((integrable_const _).sub ((hpotN_int_M.const_mul 2).const_mul θ_N))
        (hV_int_M.const_mul θ_N),
      integral_sub
        (f := fun _ ↦ -Real.log L_N)
        (g := fun x ↦ θ_N * (2 * potentialField g (μ_N : Measure (Space d)) x))
        (integrable_const _) ((hpotN_int_M.const_mul 2).const_mul θ_N),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul, hcross_eq]
    ring
  have hint_logN_N :
      (boltzmannEntropy (μ_N : Measure (Space d))).toReal =
      -Real.log L_N - 2 * θ_N * interactionEnergy g (μ_N : Measure (Space d)) -
        θ_N * ∫ x, V x ∂(μ_N : Measure (Space d)) := by
    rw [hentN_eq]
    simp_rw [hlog_ρN]
    rw [integral_sub
        (f := fun x ↦ -Real.log L_N - θ_N * (2 * potentialField g (μ_N : Measure (Space d)) x))
        (g := fun x ↦ θ_N * V x)
        ((integrable_const _).sub ((hpotN_int_N.const_mul 2).const_mul θ_N))
        (hV_int_N.const_mul θ_N),
      integral_sub
        (f := fun _ ↦ -Real.log L_N)
        (g := fun x ↦ θ_N * (2 * potentialField g (μ_N : Measure (Space d)) x))
        (integrable_const _) ((hpotN_int_N.const_mul 2).const_mul θ_N),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul, hselfN_eq]
    ring
  have hquad_nn :
      0 ≤ interactionEnergy g (μ_M : Measure (Space d)) +
        interactionEnergy g (μ_N : Measure (Space d)) -
        2 * ∫ p : Space d × Space d, g (p.1 - p.2) ∂((μ_M : Measure (Space d)).prod
          (μ_N : Measure (Space d))) := by
    by_cases heq : μ_M = μ_N
    · rw [heq, ← interactionEnergy_def]; linarith
    · exact (interactionEnergy_sub_pos_of_ne hg heq).le
  have hθ_diff : θ_N - θ_M = (k : ℝ) * β := by
    dsimp only [θ_N, θ_M]
    have hN_cast : (N : ℝ) = ((N - k : ℕ) : ℝ) + (k : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hk.le).symm
    rw [hN_cast]; ring
  have hinter_M_le : interactionEnergy g (μ_M : Measure (Space d)) ≤ g 0 := by
    rw [interactionEnergy_def]
    calc ∫ p : Space d × Space d, g (p.1 - p.2) ∂((μ_M : Measure (Space d)).prod
          (μ_M : Measure (Space d)))
        ≤ ∫ _ : Space d × Space d, g 0 ∂((μ_M : Measure (Space d)).prod
            (μ_M : Measure (Space d))) :=
          integral_mono (hg_prod_int _ _) (integrable_const _) fun p ↦ hg.le_zero _
      _ = g 0 := by simp
  have hinter_N_nn : 0 ≤ interactionEnergy g (μ_N : Measure (Space d)) :=
    interactionEnergy_nonneg hg (μ_N : Measure (Space d))
  have hkl_le : (klDiv (μ_M : Measure (Space d)) (μ_N : Measure (Space d))).toReal ≤
      (k : ℝ) * β * g 0 := by
    have h1 : (klDiv (μ_M : Measure (Space d)) (μ_N : Measure (Space d))).toReal ≤
        (k : ℝ) * β * (interactionEnergy g (μ_M : Measure (Space d)) -
          interactionEnergy g (μ_N : Measure (Space d))) := by
      rw [hkl_toReal, ← hentM_eq, hint_logN_M]
      have hquad_mul : 0 ≤ θ_N * (interactionEnergy g (μ_M : Measure (Space d)) +
          interactionEnergy g (μ_N : Measure (Space d)) -
          2 * ∫ p : Space d × Space d, g (p.1 - p.2) ∂((μ_M : Measure (Space d)).prod
            (μ_N : Measure (Space d)))) :=
        mul_nonneg hθN_pos.le hquad_nn
      have h_id :
          (boltzmannEntropy (μ_M : Measure (Space d))).toReal -
            (-Real.log L_N - 2 * θ_N *
              (∫ p : Space d × Space d, g (p.1 - p.2) ∂((μ_M : Measure (Space d)).prod
                (μ_N : Measure (Space d)))) -
              θ_N * ∫ x, V x ∂(μ_M : Measure (Space d))) +
            θ_N * (interactionEnergy g (μ_M : Measure (Space d)) +
              interactionEnergy g (μ_N : Measure (Space d)) -
              2 * ∫ p : Space d × Space d, g (p.1 - p.2) ∂((μ_M : Measure (Space d)).prod
                (μ_N : Measure (Space d)))) =
          (θ_M * interactionEnergy g (μ_M : Measure (Space d)) +
            θ_N * (∫ x, V x ∂(μ_M : Measure (Space d))) +
            (boltzmannEntropy (μ_M : Measure (Space d))).toReal) -
          (θ_M * interactionEnergy g (μ_N : Measure (Space d)) +
            θ_N * (∫ x, V x ∂(μ_N : Measure (Space d))) +
            (boltzmannEntropy (μ_N : Measure (Space d))).toReal) +
          (θ_N - θ_M) * (interactionEnergy g (μ_M : Measure (Space d)) -
            interactionEnergy g (μ_N : Measure (Space d))) := by
        rw [hint_logN_N]; ring
      rw [hθ_diff] at h_id
      linarith
    have h2 : (k : ℝ) * β * (interactionEnergy g (μ_M : Measure (Space d)) -
        interactionEnergy g (μ_N : Measure (Space d))) ≤ (k : ℝ) * β * g 0 := by
      have hkβ_nn : 0 ≤ (k : ℝ) * β := by positivity
      nlinarith
    linarith
  have hl1_etv : (∫ x : Space d, |ρ_M x - ρ_N x| ∂volume) ≤
      2 * (etvDist (μ_M : Measure (Space d)) (μ_N : Measure (Space d))).toReal := by
    have h0 := l1_diff_le_two_mul_etvDist
      (measurable_thermalDensity hg hV_tilde hθM)
      (fun x ↦ (thermalDensity_pos hg hV_tilde hθM x).le)
      (integrable_thermalDensity hg hV_tilde hθM)
      (measurable_thermalDensity hg hV hθN) (fun x ↦ (thermalDensity_pos hg hV hθN x).le)
      (integrable_thermalDensity hg hV hθN)
    rwa [← hμM_eq, ← hμN_eq] at h0
  have hpinsker : (etvDist (μ_M : Measure (Space d)) (μ_N : Measure (Space d))) ^ 2 ≤
      2 * klDiv (μ_M : Measure (Space d)) (μ_N : Measure (Space d)) :=
    TauCeti.etvDist_sq_le_two_mul_klDiv
  have hpinsker_real :
      (etvDist (μ_M : Measure (Space d)) (μ_N : Measure (Space d))).toReal ^ 2 ≤
      2 * ((k : ℝ) * β * g 0) := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hkl_ne_top) hpinsker
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h1
    linarith
  have hetv_le :
      (etvDist (μ_M : Measure (Space d)) (μ_N : Measure (Space d))).toReal ≤
      2 * Real.sqrt ((k : ℝ) * β * g 0) := by
    have hsq_le :
        (etvDist (μ_M : Measure (Space d)) (μ_N : Measure (Space d))).toReal ^ 2 ≤
        (2 * Real.sqrt ((k : ℝ) * β * g 0)) ^ 2 := by
      have hkβg_nn : 0 ≤ (k : ℝ) * β * g 0 := by have := hg.zero_pos.le; positivity
      calc (etvDist (μ_M : Measure (Space d)) (μ_N : Measure (Space d))).toReal ^ 2
          ≤ 2 * ((k : ℝ) * β * g 0) := hpinsker_real
        _ ≤ 4 * ((k : ℝ) * β * g 0) := by linarith
        _ = (2 * Real.sqrt ((k : ℝ) * β * g 0)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hkβg_nn]; ring
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  linarith

end TiltedPotential

end Papers.arxiv_2405_02625
