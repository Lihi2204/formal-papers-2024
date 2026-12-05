module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "A straightforward proof of
   the critical value in the Hegselmann-Krause model: up to one-half", arXiv:2408.03718,
   https://arxiv.org/abs/2408.03718. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03718.QuantileSetup

/-!
# Boundary-Inclusive Connectedness Preservation (`ε ≥ 1/2`)

Formalizes the boundary-inclusive connectedness preservation result covering all `ε ≥ 1/2`
(including `ε = 1/2`, where the single-midpoint event `ℋ_t` at `t = 0` fails with positive
probability; see `README.md#formalization-notes`, Note 2):

- `QuantileConnWitness n ε x₀`: `1 ≤ n` and `opinionGraph ε (hkOrbit ε x₀ t)` is connected for
  every `t ≥ 0`.
- `tendsto_prob_quantileConnWitness_of_ge_half`: for every `ε ≥ 1/2`,
  `P(QuantileConnWitness n ε x₀) → 1` as `n → ∞` under `uniformOpinionMeasure n`.

## Main declarations

- `Papers.arxiv_2408_03718.QuantileConnWitness`
- `Papers.arxiv_2408_03718.tendsto_prob_quantileConnWitness_of_ge_half`
-/

public section

namespace Papers.arxiv_2408_03718

open Filter MeasureTheory ProbabilityTheory Topology

section QuantilePreservation

/-- **Boundary-inclusive connectedness persistence witness (`ε ≥ 1/2`)**:
for `1 ≤ n`, the synchronous trajectory `hkOrbit ε x₀ t` maintains a connected opinion graph
`opinionGraph ε (hkOrbit ε x₀ t)` for every time `t ≥ 0`. -/
def QuantileConnWitness (n : ℕ) (ε : ℝ) (x₀ : Fin n → ℝ) : Prop :=
  1 ≤ n ∧ ∀ t : ℕ, (opinionGraph ε (hkOrbit ε x₀ t)).Connected

/-- Unfolding characterization of `QuantileConnWitness`. -/
theorem quantileConnWitness_iff {n : ℕ} {ε : ℝ} {x₀ : Fin n → ℝ} :
    QuantileConnWitness n ε x₀ ↔
      1 ≤ n ∧ ∀ t : ℕ, (opinionGraph ε (hkOrbit ε x₀ t)).Connected := by
  unfold QuantileConnWitness
  rfl

/-- Upper bound on the agent count in a union of `1/120`-grid bins under `BalancedSixthConfig`. -/
private lemma card_biUnion_bin120_le_aux {n : ℕ} {x : Fin n → ℝ} (hb : BalancedSixthConfig n x)
    (S : Finset (Fin 120)) :
    ((S.biUnion fun m : Fin 120 ↦
      Finset.univ.filter fun i : Fin n ↦
        x i ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120)).card : ℝ) ≤
      (S.card : ℝ) * ((17 / 2000 : ℝ) * n) := by
  classical
  have hcard : (S.biUnion fun m : Fin 120 ↦
      Finset.univ.filter fun i : Fin n ↦
        x i ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120)).card ≤
      ∑ m ∈ S, intervalCount ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) x := by
    calc
      (S.biUnion fun m : Fin 120 ↦
          Finset.univ.filter fun i : Fin n ↦
            x i ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120)).card ≤
          ∑ m ∈ S, (Finset.univ.filter fun i : Fin n ↦
            x i ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120)).card :=
        Finset.card_biUnion_le
      _ = ∑ m ∈ S, intervalCount ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) x := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [intervalCount_def]
  calc
    ((S.biUnion fun m : Fin 120 ↦
        Finset.univ.filter fun i : Fin n ↦
          x i ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120)).card : ℝ) ≤
        ∑ m ∈ S, (intervalCount ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) x : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ _m ∈ S, (17 / 2000 : ℝ) * n :=
      Finset.sum_le_sum fun m _ ↦ (balancedSixthConfig_iff.mp hb).2.2.2.2.2.2.1 m
    _ = (S.card : ℝ) * ((17 / 2000 : ℝ) * n) := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- Every point in `[0, 1]` lies in one of the `120` bins `[m/120, (m+1)/120]`. -/
private lemma mem_bin120_aux {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ m : Fin 120, y ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) := by
  let idx : ℕ := min 119 ⌊120 * y⌋₊
  have hidx_lt : idx < 120 := by omega
  refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
  · rw [div_le_iff₀ (by norm_num)]
    have hfl : (⌊120 * y⌋₊ : ℝ) ≤ 120 * y := Nat.floor_le (by linarith [hy.1])
    have hmin : (idx : ℝ) ≤ ⌊120 * y⌋₊ := Nat.cast_le.mpr (min_le_right _ _)
    linarith
  · rw [le_div_iff₀ (by norm_num)]
    by_cases htop : 119 ≤ ⌊120 * y⌋₊
    · have hidx_eq : (idx : ℝ) = 119 := by
        have : idx = 119 := min_eq_left htop
        simp [this]
      linarith [hy.2]
    · push Not at htop
      have hidx_eq : idx = ⌊120 * y⌋₊ := min_eq_right htop.le
      have hidx_real : (idx : ℝ) = (⌊120 * y⌋₊ : ℝ) := by exact_mod_cast hidx_eq
      have hlt := Nat.lt_floor_add_one (120 * y)
      dsimp only
      linarith

/-- Under `BalancedSixthConfig n x₀` (`n ≥ 240`) and `1/2 ≤ ε ≤ 3/4`, one synchronous step
`hkOrbit ε x₀ 1` satisfies `SingleMidpointConnWitness n ε (hkOrbit ε x₀ 1)`. -/
private lemma singleMidpointConnWitness_step1_of_balanced {n : ℕ} (hn : 240 ≤ n)
    {ε : ℝ} (hε_low : 1 / 2 ≤ ε) (hε_high : ε ≤ 3 / 4)
    {x₀ : Fin n → ℝ} (hb : BalancedSixthConfig n x₀) :
    SingleMidpointConnWitness n ε (hkOrbit ε x₀ 1) := by
  classical
  have hε0 : 0 ≤ ε := by linarith
  have hx01 : ∀ i : Fin n, x₀ i ∈ Set.Icc (0 : ℝ) 1 := (balancedSixthConfig_iff.mp hb).1
  let y : Fin n → ℝ := hkStep ε x₀
  have hy_eq : hkOrbit ε x₀ 1 = y := by rw [hkOrbit_succ, hkOrbit_zero]
  rw [hy_eq]
  obtain ⟨hy_all, hy_left, hy_right⟩ := hkStep_one_bounds_of_balanced hn hε_low hε_high hb
  have hy01 : ∀ i : Fin n, y i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨by linarith [(hy_all i).1], by linarith [(hy_all i).2]⟩
  have hcount_left : 2 * n ≤ 3 * (Finset.univ.filter fun i : Fin n ↦ y i ≤ 7 / 10).card := by
    let S_top := Finset.univ.filter fun m : Fin 120 ↦ 84 ≤ m.1
    have hcompl_sub : (Finset.univ.filter fun i : Fin n ↦ ¬ y i ≤ 7 / 10) ⊆
        S_top.biUnion fun m : Fin 120 ↦
          Finset.univ.filter fun i : Fin n ↦
            x₀ i ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) := by
      intro i hi
      have hnot := (Finset.mem_filter.mp hi).2
      have hgt : 7 / 10 < x₀ i := lt_of_not_ge fun hle ↦ hnot (hy_left i hle)
      obtain ⟨m, hm⟩ := mem_bin120_aux (hx01 i)
      refine Finset.mem_biUnion.mpr ⟨m, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hm_gt : (83 : ℝ) < (m.1 : ℝ) := by linarith [hm.2]
      have hm_nat : 84 ≤ m.1 := by exact_mod_cast hm_gt
      omega
    have hStop_card : (S_top.card : ℝ) ≤ 36 := by
      have hsub_t : S_top.image (fun m : Fin 120 ↦ m.1) ⊆ Finset.Ico 84 120 := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hm).2, m.2⟩
      have hinj : Set.InjOn (fun m : Fin 120 ↦ m.1) S_top := fun _ _ _ _ h ↦ Fin.ext h
      have hnat : S_top.card ≤ 36 := by
        calc
          S_top.card = (S_top.image fun m : Fin 120 ↦ m.1).card :=
            (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Ico 84 120).card := Finset.card_le_card hsub_t
          _ = 36 := by simp
      exact_mod_cast hnat
    have hbad_real : ((Finset.univ.filter fun i : Fin n ↦ ¬ y i ≤ 7 / 10).card : ℝ) ≤
        (13 / 40 : ℝ) * n := by
      have h1 := (Nat.cast_le.mpr (Finset.card_le_card hcompl_sub)).trans
        (card_biUnion_bin120_le_aux hb S_top)
      calc
        ((Finset.univ.filter fun i : Fin n ↦ ¬ y i ≤ 7 / 10).card : ℝ) ≤
            (S_top.card : ℝ) * ((17 / 2000 : ℝ) * n) := h1
        _ ≤ 36 * ((17 / 2000 : ℝ) * n) := by gcongr
        _ ≤ (13 / 40 : ℝ) * n := by linarith
    have hpart : (Finset.univ.filter fun i : Fin n ↦ y i ≤ 7 / 10) ∪
        (Finset.univ.filter fun i : Fin n ↦ ¬ y i ≤ 7 / 10) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ y i ≤ 7 / 10)
        (Finset.univ.filter fun i : Fin n ↦ ¬ y i ≤ 7 / 10) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsum_nat : (Finset.univ.filter fun i : Fin n ↦ y i ≤ 7 / 10).card +
        (Finset.univ.filter fun i : Fin n ↦ ¬ y i ≤ 7 / 10).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]
    have hsum_real : ((Finset.univ.filter fun i : Fin n ↦ y i ≤ 7 / 10).card : ℝ) +
        ((Finset.univ.filter fun i : Fin n ↦ ¬ y i ≤ 7 / 10).card : ℝ) = n := by
      exact_mod_cast hsum_nat
    have hgood_real : (2 : ℝ) * n ≤
        3 * ((Finset.univ.filter fun i : Fin n ↦ y i ≤ 7 / 10).card : ℝ) := by linarith
    exact_mod_cast hgood_real
  have hcount_right : 2 * n ≤ 3 * (Finset.univ.filter fun i : Fin n ↦ 3 / 10 ≤ y i).card := by
    let S_bot := Finset.univ.filter fun m : Fin 120 ↦ m.1 < 36
    have hcompl_sub : (Finset.univ.filter fun i : Fin n ↦ ¬ 3 / 10 ≤ y i) ⊆
        S_bot.biUnion fun m : Fin 120 ↦
          Finset.univ.filter fun i : Fin n ↦
            x₀ i ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) := by
      intro i hi
      have hnot := (Finset.mem_filter.mp hi).2
      have hlt : x₀ i < 3 / 10 := lt_of_not_ge fun hge ↦ hnot (hy_right i hge)
      obtain ⟨m, hm⟩ := mem_bin120_aux (hx01 i)
      refine Finset.mem_biUnion.mpr ⟨m, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hm_lt : (m.1 : ℝ) < 36 := by linarith [hm.1]
      exact_mod_cast hm_lt
    have hSbot_card : (S_bot.card : ℝ) ≤ 36 := by
      have hsub_b : S_bot.image (fun m : Fin 120 ↦ m.1) ⊆ Finset.range 36 := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
      have hinj : Set.InjOn (fun m : Fin 120 ↦ m.1) S_bot := fun _ _ _ _ h ↦ Fin.ext h
      have hnat : S_bot.card ≤ 36 := by
        calc
          S_bot.card = (S_bot.image fun m : Fin 120 ↦ m.1).card :=
            (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range 36).card := Finset.card_le_card hsub_b
          _ = 36 := Finset.card_range 36
      exact_mod_cast hnat
    have hbad_real : ((Finset.univ.filter fun i : Fin n ↦ ¬ 3 / 10 ≤ y i).card : ℝ) ≤
        (13 / 40 : ℝ) * n := by
      have h1 := (Nat.cast_le.mpr (Finset.card_le_card hcompl_sub)).trans
        (card_biUnion_bin120_le_aux hb S_bot)
      calc
        ((Finset.univ.filter fun i : Fin n ↦ ¬ 3 / 10 ≤ y i).card : ℝ) ≤
            (S_bot.card : ℝ) * ((17 / 2000 : ℝ) * n) := h1
        _ ≤ 36 * ((17 / 2000 : ℝ) * n) := by gcongr
        _ ≤ (13 / 40 : ℝ) * n := by linarith
    have hpart : (Finset.univ.filter fun i : Fin n ↦ 3 / 10 ≤ y i) ∪
        (Finset.univ.filter fun i : Fin n ↦ ¬ 3 / 10 ≤ y i) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ 3 / 10 ≤ y i)
        (Finset.univ.filter fun i : Fin n ↦ ¬ 3 / 10 ≤ y i) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsum_nat : (Finset.univ.filter fun i : Fin n ↦ 3 / 10 ≤ y i).card +
        (Finset.univ.filter fun i : Fin n ↦ ¬ 3 / 10 ≤ y i).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]
    have hsum_real : ((Finset.univ.filter fun i : Fin n ↦ 3 / 10 ≤ y i).card : ℝ) +
        ((Finset.univ.filter fun i : Fin n ↦ ¬ 3 / 10 ≤ y i).card : ℝ) = n := by
      exact_mod_cast hsum_nat
    have hgood_real : (2 : ℝ) * n ≤
        3 * ((Finset.univ.filter fun i : Fin n ↦ 3 / 10 ≤ y i).card : ℝ) := by linarith
    exact_mod_cast hgood_real
  let v₀ : Fin n := Tuple.sort y ⟨0, by omega⟩
  let vm : Fin n := Tuple.sort y ⟨(n + 1) / 2 - 1, by omega⟩
  let vn : Fin n := Tuple.sort y ⟨n - 1, by omega⟩
  have hvm_le : y vm ≤ 7 / 10 := by
    have h := sortedOpinion_le_of_lt_intervalCount hy01
      (b := 7 / 10) (k := ⟨(n + 1) / 2 - 1, by omega⟩) (by
        rw [intervalCount_def]
        have hsub : (Finset.univ.filter fun i : Fin n ↦ y i ≤ 7 / 10) ⊆
            Finset.univ.filter fun i : Fin n ↦ y i ∈ Set.Icc (0 : ℝ) (7 / 10) := by
          intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hy01 i).1, (Finset.mem_filter.mp hi).2⟩
        have hle := Finset.card_le_card hsub
        dsimp only
        omega)
    simpa [sortedOpinion_def, vm] using h
  have hvm_ge : 3 / 10 ≤ y vm := by
    by_contra hlt
    push Not at hlt
    have hpart : (Finset.univ.filter fun i : Fin n ↦ 3 / 10 ≤ y i) ∪
        (Finset.univ.filter fun i : Fin n ↦ y i < 3 / 10) = Finset.univ := by
      ext i; simp [le_or_gt]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ 3 / 10 ≤ y i)
        (Finset.univ.filter fun i : Fin n ↦ y i < 3 / 10) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hsum : (Finset.univ.filter fun i : Fin n ↦ 3 / 10 ≤ y i).card +
        (Finset.univ.filter fun i : Fin n ↦ y i < 3 / 10).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]
    have hlow_card : (Finset.univ.filter fun i : Fin n ↦ y i < 3 / 10).card ≤
        (n + 1) / 2 - 1 := by omega
    have hsub_sort : (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ (n + 1) / 2 - 1) ⊆
        Finset.univ.filter fun j : Fin n ↦ y (Tuple.sort y j) < 3 / 10 := by
      intro j hj
      have hj_le : j ≤ ⟨(n + 1) / 2 - 1, by omega⟩ := (Finset.mem_filter.mp hj).2
      have hm := sortedOpinion_monotone y hj_le
      rw [sortedOpinion_def, sortedOpinion_def] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.trans_lt hlt⟩
    have hcard_sort : (Finset.univ.filter fun j : Fin n ↦ y (Tuple.sort y j) < 3 / 10).card =
        (Finset.univ.filter fun i : Fin n ↦ y i < 3 / 10).card := by
      refine Finset.card_bij (fun j _ ↦ Tuple.sort y j) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ h; exact (Tuple.sort y).injective h
      · intro i hi
        refine ⟨(Tuple.sort y).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (Tuple.sort y).apply_symm_apply i⟩
        simpa using (Finset.mem_filter.mp hi).2
    have hcard_idx : (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ (n + 1) / 2 - 1).card =
        (n + 1) / 2 := by
      have himg : (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ (n + 1) / 2 - 1).image
          (fun j : Fin n ↦ j.1) = Finset.range ((n + 1) / 2) := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; omega
        · intro ha; exact ⟨⟨a, by omega⟩, by dsimp only; omega, rfl⟩
      have hinj : Set.InjOn (fun j : Fin n ↦ j.1)
          (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ (n + 1) / 2 - 1) := fun _ _ _ _ h ↦ Fin.ext h
      rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
    have hle_cards := Finset.card_le_card hsub_sort
    omega
  have hv₀_le_all : ∀ i : Fin n, y v₀ ≤ y i := by
    intro i
    have hle : (⟨0, by omega⟩ : Fin n) ≤ (Tuple.sort y).symm i := Fin.le_def.mpr (Nat.zero_le _)
    have hm := sortedOpinion_monotone y hle
    simpa [sortedOpinion_def, v₀] using hm
  have hall_le_vn : ∀ i : Fin n, y i ≤ y vn := by
    intro i
    have hle : (Tuple.sort y).symm i ≤ ⟨n - 1, by omega⟩ :=
      Fin.le_def.mpr (Nat.le_pred_of_lt ((Tuple.sort y).symm i).2)
    have hm := sortedOpinion_monotone y hle
    simpa [sortedOpinion_def, vn] using hm
  have hNvm_univ : neighborSet ε y vm = Finset.univ := by
    ext i
    simp only [mem_neighborSet, Finset.mem_univ, iff_true, abs_le]
    constructor <;> linarith [(hy_all i).1, (hy_all i).2]
  have hNv₀_large : 2 * n ≤ 3 * (neighborSet ε y v₀).card := by
    refine hcount_left.trans (Nat.mul_le_mul_left 3 (Finset.card_le_card fun i hi ↦ ?_))
    have hxi := (Finset.mem_filter.mp hi).2
    rw [mem_neighborSet, abs_le]
    constructor <;> linarith [(hy_all v₀).1, hv₀_le_all i, hxi, hε_low]
  have hNvn_large : 2 * n ≤ 3 * (neighborSet ε y vn).card := by
    refine hcount_right.trans (Nat.mul_le_mul_left 3 (Finset.card_le_card fun i hi ↦ ?_))
    have hxi := (Finset.mem_filter.mp hi).2
    rw [mem_neighborSet, abs_le]
    constructor <;> linarith [(hy_all vn).2, hall_le_vn i, hxi, hε_low]
  rw [singleMidpointConnWitness_iff]
  refine ⟨by omega, ?_, ?_⟩
  · refine edgeOverlapGood_iff.mpr ⟨?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith [(hy_all v₀).1, hv₀_le_all vm, hvm_le, hε_low]
    · have hinter : (neighborSet ε y v₀ ∩ neighborSet ε y vm).card = (neighborSet ε y v₀).card := by
        rw [hNvm_univ, Finset.inter_univ]
      have hdiff1 : (neighborSet ε y v₀ \ neighborSet ε y vm).card = 0 := by
        rw [hNvm_univ, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _),
          Finset.card_empty]
      have hdiff2 : (neighborSet ε y vm \ neighborSet ε y v₀).card =
          n - (neighborSet ε y v₀).card := by
        rw [hNvm_univ, Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl,
          Fintype.card_fin]
      have hle_univ : (neighborSet ε y v₀).card ≤ n := by
        simpa using (neighborSet ε y v₀).card_le_univ
      dsimp only [v₀, vm] at hNv₀_large hinter hdiff1 hdiff2 hle_univ ⊢
      omega
  · refine edgeOverlapGood_iff.mpr ⟨?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith [(hy_all vn).2, hall_le_vn vm, hvm_ge, hε_low]
    · have hinter : (neighborSet ε y vm ∩ neighborSet ε y vn).card = (neighborSet ε y vn).card := by
        rw [hNvm_univ, Finset.univ_inter]
      have hdiff1 : (neighborSet ε y vm \ neighborSet ε y vn).card =
          n - (neighborSet ε y vn).card := by
        rw [hNvm_univ, Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl,
          Fintype.card_fin]
      have hdiff2 : (neighborSet ε y vn \ neighborSet ε y vm).card = 0 := by
        rw [hNvm_univ, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _),
          Finset.card_empty]
      have hle_univ : (neighborSet ε y vn).card ≤ n := by
        simpa using (neighborSet ε y vn).card_le_univ
      dsimp only [vm, vn] at hNvn_large hinter hdiff1 hdiff2 hle_univ ⊢
      omega

/-- Under `BalancedSixthConfig n x₀` (`n ≥ 240`) and `1/2 ≤ ε ≤ 3/4`, the opinion graph remains
connected for all `t ≥ 0`. -/
private lemma forall_connected_of_balanced {n : ℕ} (hn : 240 ≤ n)
    {ε : ℝ} (hε_low : 1 / 2 ≤ ε) (hε_high : ε ≤ 3 / 4)
    {x₀ : Fin n → ℝ} (hb : BalancedSixthConfig n x₀) :
    ∀ t : ℕ, (opinionGraph ε (hkOrbit ε x₀ t)).Connected := by
  have hε0 : 0 ≤ ε := by linarith
  have hconn0 : (opinionGraph ε x₀).Connected :=
    (connected_zero_and_one_of_balanced hn hε_low hb).1
  have hw1 : SingleMidpointConnWitness n ε (hkOrbit ε x₀ 1) :=
    singleMidpointConnWitness_step1_of_balanced hn hε_low hε_high hb
  have hwt : ∀ k : ℕ, SingleMidpointConnWitness n ε (hkOrbit ε x₀ (k + 1)) := by
    intro k
    induction k with
    | zero => exact hw1
    | succ k ih =>
      rw [hkOrbit_succ]
      exact singleMidpointConnWitness_hkStep hε0 ih
  intro t
  cases t with
  | zero =>
    rw [hkOrbit_zero]
    exact hconn0
  | succ k => exact connected_of_singleMidpointConnWitness ε (hwt k)

/-- **Lemma (`\ref{condition to preserve connectedness}` — full regime `ε ≥ 1/2`)**:
For every confidence threshold `ε ≥ 1/2`, the probability that the opinion graph
`opinionGraph ε (hkOrbit ε x₀ t)` remains connected for all `t ≥ 0` tends to `1` as `n → ∞`. -/
theorem tendsto_prob_quantileConnWitness_of_ge_half {ε : ℝ} (hε : 1 / 2 ≤ ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (uniformOpinionMeasure n).real
        {x₀ : Fin n → ℝ | QuantileConnWitness n ε x₀})
      Filter.atTop (nhds 1) := by
  by_cases hε_gt : 3 / 4 < ε
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_prob_singleMidpointConnWitness_of_gt_three_quarters hε_gt) tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      refine MeasureTheory.measureReal_mono
        (h₂ := measure_ne_top (uniformOpinionMeasure n) _) fun x₀ hx₀ ↦ ?_
      exact ⟨by omega, fun t ↦ connected_of_singleMidpointConnWitness ε (hx₀ t)⟩
    · filter_upwards with n
      have hle := MeasureTheory.measureReal_mono (h₂ := measure_ne_top (uniformOpinionMeasure n) _)
        (Set.subset_univ {x₀ : Fin n → ℝ | QuantileConnWitness n ε x₀})
      simp at hle
      simp
  · push Not at hε_gt
    let err : ℕ → ℝ := fun n ↦
      Real.exp (-((1 / 120 : ℝ) * n)) + Real.exp (-((1 / 120 : ℝ) * n)) +
        (∑ _r : Fin 5, Real.exp (-((1 / 48020 : ℝ) * n))) +
        (∑ _r : Fin 5, Real.exp (-((11 / 1248480 : ℝ) * n))) +
        Real.exp (-((29 / 60 : ℝ) * n) * ((1 / 70 : ℝ) ^ 2) / 2) +
        Real.exp (-((29 / 60 : ℝ) * n) * ((1 / 70 : ℝ) ^ 2) / 2) +
        (∑ _m : Fin 120, Real.exp (-((1 / 120 : ℝ) * n) * ((1 / 50 : ℝ) ^ 2) / 3)) +
        (∑ _s : Fin 40, Real.exp (-((1 / 40 : ℝ) * n) * ((1 / 100 : ℝ) ^ 2) / 2))
    have hbound : ∀ n : ℕ, 240 ≤ n →
        1 - err n ≤
          (uniformOpinionMeasure n).real {x₀ : Fin n → ℝ | QuantileConnWitness n ε x₀} := by
      intro n hn
      have hn_real : (240 : ℝ) ≤ n := by exact_mod_cast hn
      let A := {x₀ : Fin n → ℝ | QuantileConnWitness n ε x₀}
      let B₀ := {x₀ : Fin n → ℝ | ¬ ∀ i : Fin n, x₀ i ∈ Set.Icc (0 : ℝ) 1}
      let B₁ := {x₀ : Fin n → ℝ | intervalCount 0 (1 / 120) x₀ = 0}
      let B₂ := {x₀ : Fin n → ℝ | intervalCount (119 / 120) 1 x₀ = 0}
      let B₃ : Fin 5 → Set (Fin n → ℝ) := fun r ↦
        {x₀ : Fin n → ℝ | (1 + (1 / 60) / ((10 * (r.1 + 1 : ℝ) - 1) / 60)) *
          (((10 * (r.1 + 1 : ℝ) - 1) / 60) * n) ≤
          (intervalCount 0 ((10 * (r.1 + 1 : ℝ) - 1) / 60) x₀ : ℝ)}
      let B₄ : Fin 5 → Set (Fin n → ℝ) := fun r ↦
        {x₀ : Fin n → ℝ | (intervalCount 0 ((10 * (r.1 + 1 : ℝ) + 1) / 60) x₀ : ℝ) ≤
          (1 - (1 / 120) / ((10 * (r.1 + 1 : ℝ) + 1) / 60)) *
            (((10 * (r.1 + 1 : ℝ) + 1) / 60) * n)}
      let B₅ := {x₀ : Fin n → ℝ | (intervalCount (1 / 60) (1 / 2) x₀ : ℝ) ≤
        (1 - 1 / 70) * ((29 / 60 : ℝ) * n)}
      let B₆ := {x₀ : Fin n → ℝ | (intervalCount (1 / 2) (59 / 60) x₀ : ℝ) ≤
        (1 - 1 / 70) * ((29 / 60 : ℝ) * n)}
      let B₇ : Fin 120 → Set (Fin n → ℝ) := fun m ↦
        {x₀ : Fin n → ℝ | (1 + 1 / 50) * ((1 / 120 : ℝ) * n) ≤
          (intervalCount ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) x₀ : ℝ)}
      let B₈ : Fin 40 → Set (Fin n → ℝ) := fun s ↦
        {x₀ : Fin n → ℝ | ((bin40Set x₀ s).card : ℝ) ≤
          (1 - 1 / 100) * ((1 / 40 : ℝ) * n)}
      let Bad := B₀ ∪ B₁ ∪ B₂ ∪ (⋃ r : Fin 5, B₃ r) ∪ (⋃ r : Fin 5, B₄ r) ∪
        B₅ ∪ B₆ ∪ (⋃ m : Fin 120, B₇ m) ∪ (⋃ s : Fin 40, B₈ s)
      have hcompl_sub : Aᶜ ⊆ Bad := by
        intro x₀ hx₀
        by_contra hnot_bad
        simp only [Bad, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot_bad
        rcases hnot_bad with ⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩, hb8⟩
        dsimp only [B₀, B₁, B₂, B₃, B₄, B₅, B₆, B₇, B₈, Set.mem_ofPred_eq] at *
        simp only [not_le] at hb3 hb4 hb5 hb6 hb7 hb8
        have hbal : BalancedSixthConfig n x₀ := by
          refine balancedSixthConfig_iff.mpr ⟨not_not.mp hb0, Nat.pos_of_ne_zero hb1,
            Nat.pos_of_ne_zero hb2, ?_, ?_, ?_, ?_, ?_⟩
          · intro r
            have hr_ge : (1 : ℝ) ≤ (r.1 + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ r.1 + 1)
            have hr_le : (r.1 + 1 : ℝ) ≤ 5 := by exact_mod_cast (by omega : r.1 + 1 ≤ 5)
            constructor
            · have h1 := hb3 r
              have hden : (10 * (r.1 + 1 : ℝ) - 1) / 60 ≠ 0 := by linarith
              have heq : (1 + (1 / 60) / ((10 * (r.1 + 1 : ℝ) - 1) / 60)) *
                  (((10 * (r.1 + 1 : ℝ) - 1) / 60) * n) =
                  (1 / 6 : ℝ) * ((r.1 + 1 : ℝ) * n) := by
                rw [add_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hden]
                ring
              rw [heq] at h1
              have h2 : (1 / 6 : ℝ) * ((r.1 + 1 : ℝ) * n) ≤
                  ((((r.1 + 1) * n) / 6 + 1 : ℕ) : ℝ) := by
                have hcast : (((r.1 + 1) * n - 5 : ℕ) : ℝ) ≤
                    6 * ((((r.1 + 1) * n) / 6 : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : (r.1 + 1) * n - 5 ≤ 6 * (((r.1 + 1) * n) / 6))
                have hsub : (((r.1 + 1) * n - 5 : ℕ) : ℝ) = ((r.1 + 1 : ℝ) * n) - 5 := by
                  rw [Nat.cast_sub (by nlinarith : 5 ≤ (r.1 + 1) * n)]
                  push_cast; ring
                push_cast
                linarith
              exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp (h1.trans_le h2))
            · have h1 := hb4 r
              have hden : (10 * (r.1 + 1 : ℝ) + 1) / 60 ≠ 0 := by linarith
              have heq : (1 - (1 / 120) / ((10 * (r.1 + 1 : ℝ) + 1) / 60)) *
                  (((10 * (r.1 + 1 : ℝ) + 1) / 60) * n) =
                  (1 / 6 : ℝ) * ((r.1 + 1 : ℝ) * n) + (1 / 120 : ℝ) * n := by
                rw [sub_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hden]
                ring
              rw [heq] at h1
              have h2 : ((((r.1 + 1) * n) / 6 : ℕ) : ℝ) <
                  (1 / 6 : ℝ) * ((r.1 + 1 : ℝ) * n) + (1 / 120 : ℝ) * n := by
                have hcast : (6 : ℝ) * ((((r.1 + 1) * n) / 6 : ℕ) : ℝ) ≤
                    (((r.1 + 1) * n : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : 6 * (((r.1 + 1) * n) / 6) ≤ (r.1 + 1) * n)
                push_cast at hcast
                linarith
              exact Nat.cast_lt.mp (h2.trans h1)
          · have h5 : (667 / 1400 : ℝ) * n < (intervalCount (1 / 60) (1 / 2) x₀ : ℝ) := by
              convert hb5 using 1; ring
            linarith
          · have h6 : (667 / 1400 : ℝ) * n < (intervalCount (1 / 2) (59 / 60) x₀ : ℝ) := by
              convert hb6 using 1; ring
            linarith
          · intro m
            have hm7 : ((intervalCount ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) x₀ : ℕ) : ℝ) <
                (17 / 2000 : ℝ) * n := by
              have h := hb7 m
              have hlin : (1 + 1 / 50) * ((1 / 120 : ℝ) * n) = (17 / 2000 : ℝ) * n := by ring
              linarith
            exact hm7.le
          · intro s
            have hs8 : (99 / 4000 : ℝ) * n < ((bin40Set x₀ s).card : ℝ) := by
              have h := hb8 s
              have hlin : (1 - 1 / 100) * ((1 / 40 : ℝ) * n) = (99 / 4000 : ℝ) * n := by ring
              linarith
            exact hs8.le
        exact hx₀ ⟨by omega, forall_connected_of_balanced hn hε hε_gt hbal⟩
      have hm_bad : (uniformOpinionMeasure n).real Bad ≤ err n := by
        have hu2 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
          (B₀ ∪ B₁ ∪ B₂ ∪ (⋃ r : Fin 5, B₃ r) ∪ (⋃ r : Fin 5, B₄ r) ∪
            B₅ ∪ B₆ ∪ (⋃ m : Fin 120, B₇ m)) (⋃ s : Fin 40, B₈ s)
        have hu3 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
          (B₀ ∪ B₁ ∪ B₂ ∪ (⋃ r : Fin 5, B₃ r) ∪ (⋃ r : Fin 5, B₄ r) ∪
            B₅ ∪ B₆) (⋃ m : Fin 120, B₇ m)
        have hu4 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
          (B₀ ∪ B₁ ∪ B₂ ∪ (⋃ r : Fin 5, B₃ r) ∪ (⋃ r : Fin 5, B₄ r) ∪ B₅) B₆
        have hu5 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
          (B₀ ∪ B₁ ∪ B₂ ∪ (⋃ r : Fin 5, B₃ r) ∪ (⋃ r : Fin 5, B₄ r)) B₅
        have hu6 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
          (B₀ ∪ B₁ ∪ B₂ ∪ (⋃ r : Fin 5, B₃ r)) (⋃ r : Fin 5, B₄ r)
        have hu7 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
          (B₀ ∪ B₁ ∪ B₂) (⋃ r : Fin 5, B₃ r)
        have hu8 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n) (B₀ ∪ B₁) B₂
        have hu9 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n) B₀ B₁
        have hb0 : (uniformOpinionMeasure n).real B₀ = 0 :=
          uniformOpinionMeasure_real_not_all_mem_Icc n
        have hb1 : (uniformOpinionMeasure n).real B₁ ≤ Real.exp (-((1 / 120 : ℝ) * n)) := by
          have h := intervalCount_eq_zero_prob_le n (a := 0) (b := 1 / 120)
            (by norm_num) (by norm_num) (by norm_num)
          dsimp [B₁]
          norm_num at h ⊢
          exact h
        have hb2 : (uniformOpinionMeasure n).real B₂ ≤ Real.exp (-((1 / 120 : ℝ) * n)) := by
          have h := intervalCount_eq_zero_prob_le n (a := 119 / 120) (b := 1)
            (by norm_num) (by norm_num) (by norm_num)
          dsimp [B₂]
          norm_num at h ⊢
          exact h
        have hb3 : (uniformOpinionMeasure n).real (⋃ r : Fin 5, B₃ r) ≤
            ∑ _r : Fin 5, Real.exp (-((1 / 48020 : ℝ) * n)) := by
          refine (MeasureTheory.measureReal_iUnion_fintype_le _).trans
            (Finset.sum_le_sum fun r _ ↦ ?_)
          have hr_ge : (1 : ℝ) ≤ (r.1 + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ r.1 + 1)
          have hr_le : (r.1 + 1 : ℝ) ≤ 5 := by exact_mod_cast (by omega : r.1 + 1 ≤ 5)
          let p := (10 * (r.1 + 1 : ℝ) - 1) / 60
          let d := (1 / 60 : ℝ) / p
          have hp0 : 0 < p := by dsimp [p]; linarith
          have hp1 : p ≤ 1 := by dsimp [p]; linarith
          have hd0 : 0 ≤ d := by positivity
          have hd1 : d ≤ 1 := by dsimp [d, p]; rw [div_le_one (by linarith)]; linarith
          have hch : (uniformOpinionMeasure n).real (B₃ r) ≤ Real.exp (-(p * n) * d ^ 2 / 3) := by
            simpa [B₃, p, d] using intervalCount_ge_prob_le n le_rfl hp0.le hp1 hd0 hd1
          have hp_low : 9 / 60 ≤ p := by dsimp [p]; linarith
          have hp_high : p ≤ 49 / 60 := by dsimp [p]; linarith
          have hd_low : 1 / 49 ≤ d := by
            dsimp [d, p]; rw [le_div_iff₀ (by linarith)]; linarith
          have hexp_le : Real.exp (-(p * n) * d ^ 2 / 3) ≤ Real.exp (-((1 / 48020 : ℝ) * n)) := by
            refine Real.exp_le_exp.mpr ?_
            have hsq : (1 / 49 : ℝ) ^ 2 ≤ d ^ 2 := by nlinarith
            have hmul : ((9 / 60 : ℝ) * n) * ((1 / 49 : ℝ) ^ 2) ≤ (p * n) * d ^ 2 := by
              gcongr
            linarith
          exact hch.trans hexp_le
        have hb4 : (uniformOpinionMeasure n).real (⋃ r : Fin 5, B₄ r) ≤
            ∑ _r : Fin 5, Real.exp (-((11 / 1248480 : ℝ) * n)) := by
          refine (MeasureTheory.measureReal_iUnion_fintype_le _).trans
            (Finset.sum_le_sum fun r _ ↦ ?_)
          have hr_ge : (1 : ℝ) ≤ (r.1 + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ r.1 + 1)
          have hr_le : (r.1 + 1 : ℝ) ≤ 5 := by exact_mod_cast (by omega : r.1 + 1 ≤ 5)
          let p := (10 * (r.1 + 1 : ℝ) + 1) / 60
          let d := (1 / 120 : ℝ) / p
          have hp0 : 0 < p := by dsimp [p]; linarith
          have hp1 : p ≤ 1 := by dsimp [p]; linarith
          have hd0 : 0 ≤ d := by positivity
          have hch : (uniformOpinionMeasure n).real (B₄ r) ≤ Real.exp (-(p * n) * d ^ 2 / 2) := by
            simpa [B₄, p, d] using intervalCount_le_prob_le n le_rfl hp0.le hp1 hd0
          have hp_low : 11 / 60 ≤ p := by dsimp [p]; linarith
          have hp_high : p ≤ 51 / 60 := by dsimp [p]; linarith
          have hd_low : 1 / 102 ≤ d := by
            dsimp [d, p]; rw [le_div_iff₀ (by linarith)]; linarith
          have hexp_le : Real.exp (-(p * n) * d ^ 2 / 2) ≤
              Real.exp (-((11 / 1248480 : ℝ) * n)) := by
            refine Real.exp_le_exp.mpr ?_
            have hsq : (1 / 102 : ℝ) ^ 2 ≤ d ^ 2 := by nlinarith
            have hmul : ((11 / 60 : ℝ) * n) * ((1 / 102 : ℝ) ^ 2) ≤ (p * n) * d ^ 2 := by
              gcongr
            linarith
          exact hch.trans hexp_le
        have hb5 : (uniformOpinionMeasure n).real B₅ ≤
            Real.exp (-((29 / 60 : ℝ) * n) * ((1 / 70 : ℝ) ^ 2) / 2) := by
          have h := intervalCount_le_prob_le n (a := 1 / 60) (b := 1 / 2) (δ := 1 / 70)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          dsimp [B₅]
          norm_num at h ⊢
          exact h
        have hb6 : (uniformOpinionMeasure n).real B₆ ≤
            Real.exp (-((29 / 60 : ℝ) * n) * ((1 / 70 : ℝ) ^ 2) / 2) := by
          have h := intervalCount_le_prob_le n (a := 1 / 2) (b := 59 / 60) (δ := 1 / 70)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          dsimp [B₆]
          norm_num at h ⊢
          exact h
        have hb7 : (uniformOpinionMeasure n).real (⋃ m : Fin 120, B₇ m) ≤
            ∑ _m : Fin 120, Real.exp (-((1 / 120 : ℝ) * n) * ((1 / 50 : ℝ) ^ 2) / 3) := by
          refine (MeasureTheory.measureReal_iUnion_fintype_le _).trans
            (Finset.sum_le_sum fun m _ ↦ ?_)
          have ha : 0 ≤ (m.1 : ℝ) / 120 := by positivity
          have hab : (m.1 : ℝ) / 120 ≤ ((m.1 : ℝ) + 1) / 120 :=
            div_le_div_of_nonneg_right (by linarith) (by norm_num)
          have hb' : ((m.1 : ℝ) + 1) / 120 ≤ 1 := by
            rw [div_le_one (by norm_num)]
            exact_mod_cast (by omega : m.1 + 1 ≤ 120)
          have hlen : ((m.1 : ℝ) + 1) / 120 - (m.1 : ℝ) / 120 = 1 / 120 := by ring
          simpa [B₇, hlen] using intervalCount_ge_prob_le n
            (a := (m.1 : ℝ) / 120) (b := ((m.1 : ℝ) + 1) / 120) (δ := 1 / 50)
            ha hab hb' (by norm_num) (by norm_num)
        have hb8 : (uniformOpinionMeasure n).real (⋃ s : Fin 40, B₈ s) ≤
            ∑ _s : Fin 40, Real.exp (-((1 / 40 : ℝ) * n) * ((1 / 100 : ℝ) ^ 2) / 2) := by
          refine (MeasureTheory.measureReal_iUnion_fintype_le _).trans
            (Finset.sum_le_sum fun s _ ↦ ?_)
          simpa [B₈] using card_bin40Set_le_prob_le n s (δ := 1 / 100) (by norm_num)
        dsimp only [err] at *
        linarith
      have hmono : (uniformOpinionMeasure n).real Aᶜ ≤ (uniformOpinionMeasure n).real Bad :=
        MeasureTheory.measureReal_mono (h₂ := measure_ne_top (uniformOpinionMeasure n) _) hcompl_sub
      have huniv : (uniformOpinionMeasure n).real Set.univ ≤
          (uniformOpinionMeasure n).real A + (uniformOpinionMeasure n).real Aᶜ := by
        rw [← Set.union_compl_self A]
        exact MeasureTheory.measureReal_union_le _ _
      have huniv1 : (uniformOpinionMeasure n).real Set.univ = 1 := by simp
      have hres : 1 - err n ≤ (uniformOpinionMeasure n).real A := by linarith
      simpa [A] using hres
    have hexp_zero : ∀ c : ℝ, 0 < c →
        Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(c * (n : ℝ)))) Filter.atTop (nhds 0) := by
      intro c hc
      exact Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop))
    have herr_zero : Filter.Tendsto err Filter.atTop (nhds 0) := by
      have ht1 : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-((1 / 120 : ℝ) * n)))
          Filter.atTop (nhds 0) := hexp_zero (1 / 120) (by norm_num)
      have ht3 : Filter.Tendsto (fun n : ℕ ↦ ∑ _r : Fin 5, Real.exp (-((1 / 48020 : ℝ) * n)))
          Filter.atTop (nhds 0) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simpa using tendsto_const_nhds.mul (hexp_zero (1 / 48020) (by norm_num))
      have ht4 : Filter.Tendsto (fun n : ℕ ↦ ∑ _r : Fin 5, Real.exp (-((11 / 1248480 : ℝ) * n)))
          Filter.atTop (nhds 0) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simpa using tendsto_const_nhds.mul (hexp_zero (11 / 1248480) (by norm_num))
      have ht5 : Filter.Tendsto
          (fun n : ℕ ↦ Real.exp (-((29 / 60 : ℝ) * (n : ℝ)) * ((1 / 70 : ℝ) ^ 2) / 2))
          Filter.atTop (nhds 0) := by
        have hc : 0 < (29 / 60 : ℝ) * ((1 / 70 : ℝ) ^ 2) / 2 := by norm_num
        convert hexp_zero _ hc using 2 with n
        ring_nf
      have ht7 : Filter.Tendsto
          (fun n : ℕ ↦
            ∑ _m : Fin 120, Real.exp (-((1 / 120 : ℝ) * (n : ℝ)) * ((1 / 50 : ℝ) ^ 2) / 3))
          Filter.atTop (nhds 0) := by
        have hc : 0 < (1 / 120 : ℝ) * ((1 / 50 : ℝ) ^ 2) / 3 := by norm_num
        have hterm : Filter.Tendsto
            (fun n : ℕ ↦ Real.exp (-((1 / 120 : ℝ) * (n : ℝ)) * ((1 / 50 : ℝ) ^ 2) / 3))
            Filter.atTop (nhds 0) := by
          convert hexp_zero _ hc using 2 with n
          ring_nf
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simpa using tendsto_const_nhds.mul hterm
      have ht8 : Filter.Tendsto
          (fun n : ℕ ↦
            ∑ _s : Fin 40, Real.exp (-((1 / 40 : ℝ) * (n : ℝ)) * ((1 / 100 : ℝ) ^ 2) / 2))
          Filter.atTop (nhds 0) := by
        have hc : 0 < (1 / 40 : ℝ) * ((1 / 100 : ℝ) ^ 2) / 2 := by norm_num
        have hterm : Filter.Tendsto
            (fun n : ℕ ↦ Real.exp (-((1 / 40 : ℝ) * (n : ℝ)) * ((1 / 100 : ℝ) ^ 2) / 2))
            Filter.atTop (nhds 0) := by
          convert hexp_zero _ hc using 2 with n
          ring_nf
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simpa using tendsto_const_nhds.mul hterm
      dsimp [err]
      simpa using ((((((ht1.add ht1).add ht3).add ht4).add ht5).add ht5).add ht7).add ht8
    have hlim_low : Filter.Tendsto (fun n : ℕ ↦ 1 - err n) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub herr_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 240] with n hn using hbound n hn
    · filter_upwards with n
      have hle := MeasureTheory.measureReal_mono (h₂ := measure_ne_top (uniformOpinionMeasure n) _)
        (Set.subset_univ {x₀ : Fin n → ℝ | QuantileConnWitness n ε x₀})
      simp at hle
      simp

end QuantilePreservation

end Papers.arxiv_2408_03718
