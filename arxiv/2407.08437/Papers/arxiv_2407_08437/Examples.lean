module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TEWODROS AMDEBERHAN, KEN ONO, AJIT SINGH,
   "DERIVATIVES OF THETA FUNCTIONS AS TRACES OF PARTITION EISENSTEIN SERIES", arXiv:2407.08437,
   https://arxiv.org/abs/2407.08437, DOI: https://doi.org/10.1017/nmj.2024.30. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08437.Defs
import PaperLib.Combinatorics.Enumerative.FelPolynomial.EisensteinAvatar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2407_08437.MainTheorem
import Papers.arxiv_2407_08437.ModularIdentities

/-!
# Explicit Examples and Weight-14 Quasimodular Reductions

This module formalizes Ramanujan's low-weight identities (`main.tex` lines 215–216; $U_2 = E_2$ is
imported directly as `PowerSeries.ramanujanUSeries_one_eq_eisensteinSeriesQ`) and
`Examples (1)–(3)` of Amdeberhan, Ono, and Singh (`arXiv:2407.08437`, lines 313–357), including
explicit evaluations of $\phi_U$ and $\phi_V$, the partition Eisenstein expansions of $U_6, V_8,
U_{14}, V_{14}$, their level-one modular reductions in $E_2, E_4, E_6$, and the Case-1 disproof of
the printed `1/405` prefactor typo in `U_{14}` (`main.tex:337`).

## Main declarations

- `Papers.arxiv_2407_08437.ramanujanU_two`, `Papers.arxiv_2407_08437.ramanujanU_three`:
  factored forms of Ramanujan's formulas for $U_4, U_6$ (paired with
  `PowerSeries.ramanujanUSeries_one_eq_eisensteinSeriesQ` for $U_2 = E_2$).
- `Papers.arxiv_2407_08437.ramanujanV_zero`, `Papers.arxiv_2407_08437.ramanujanV_one`,
  `Papers.arxiv_2407_08437.ramanujanV_two`, `Papers.arxiv_2407_08437.ramanujanV_three`:
  Ramanujan's formulas for $V_0, V_2, V_4, V_6$.
- `Papers.arxiv_2407_08437.phiU_three_values`,
  `Papers.arxiv_2407_08437.partitionEisensteinTrace_three_phiU`: `Examples (1)` ($t = 3$).
- `Papers.arxiv_2407_08437.phiV_four_values`,
  `Papers.arxiv_2407_08437.partitionEisensteinTrace_four_phiV`: `Examples (2)` ($t = 4$).
- `Papers.arxiv_2407_08437.ramanujanU_seven_eq`,
  `Papers.arxiv_2407_08437.ramanujanU_seven_reduced`,
  `Papers.arxiv_2407_08437.ramanujanV_seven_eq`,
  `Papers.arxiv_2407_08437.ramanujanV_seven_reduced`: `Examples (3)` ($t = 7$, weight $14$).
- `Papers.arxiv_2407_08437.ramanujanU_seven_ne_printed_erratum`,
  `Papers.arxiv_2407_08437.ramanujanU_seven_ne_printed_erratum_rat`: Case-1 disproof of the
  printed $1/405$ prefactor in `main.tex:337` (true prefactor $1/27$).

## Source correspondence

- `main.tex` (`arXiv:2407.08437`), Section 1 (lines 215–216 and
  `Examples` lines 313–357).

## Formalization Notes

- `main.tex:337` prints a prefactor of $\frac{1}{405}$ for $U_{14}$ instead of $\frac{1}{27}$;
  proved false in `ramanujanU_seven_ne_printed_erratum` and repaired in `ramanujanU_seven_eq`.
- `main.tex:347` prints $E_{14} = E_2^4 E_6$ (disproved in
  `Papers.arxiv_2407_08437.ModularIdentities`); `ramanujanU_seven_reduced` and
  `ramanujanV_seven_reduced` follow from the true relation $E_{14} = E_4^2 E_6$.
-/

public section

namespace Papers.arxiv_2407_08437

open PowerSeries PaperLib PaperLib.PowerSeries

section PartitionEnumeration

private def partitionsList : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | _ + 1, 0 => []
  | n, k + 1 =>
      (List.range (n / (k + 1) + 1)).flatMap fun m ↦
        (partitionsList (n - m * (k + 1)) k).map (List.replicate m (k + 1) ++ ·)

private lemma partitionsList_spec {n k : ℕ} {l : List ℕ} (hl : l ∈ partitionsList n k) :
    l.sum = n ∧ ∀ a ∈ l, 1 ≤ a ∧ a ≤ k := by
  induction k generalizing n l with
  | zero =>
    cases n with
    | zero =>
      simp only [partitionsList, List.mem_singleton] at hl
      subst hl
      simp
    | succ n =>
      simp [partitionsList] at hl
  | succ k ih =>
    simp only [partitionsList, List.mem_flatMap, List.mem_range, List.mem_map] at hl
    rcases hl with ⟨m, hm, l', hl', rfl⟩
    have hspec := ih hl'
    have hmul : m * (k + 1) ≤ n := by
      have hmle : m ≤ n / (k + 1) := Nat.lt_succ_iff.mp hm
      exact le_trans (Nat.mul_le_mul_right _ hmle) (Nat.div_mul_le_self n (k + 1))
    refine ⟨?_, ?_⟩
    · rw [List.sum_append, List.sum_replicate, smul_eq_mul, hspec.1]
      omega
    · intro a ha
      rw [List.mem_append] at ha
      rcases ha with ha | ha
      · rw [(List.mem_replicate.mp ha).2]
        omega
      · exact ⟨(hspec.2 a ha).1, Nat.le_succ_of_le (hspec.2 a ha).2⟩

private lemma coe_replicate (m a : ℕ) :
    (List.replicate m a : Multiset ℕ) = Multiset.replicate m a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, Multiset.replicate_succ, ← Multiset.cons_coe, ih]

private lemma exists_mem_partitionsList {n k : ℕ} {s : Multiset ℕ}
    (hsum : s.sum = n) (hb : ∀ a ∈ s, 1 ≤ a ∧ a ≤ k) :
    ∃ l ∈ partitionsList n k, (l : Multiset ℕ) = s := by
  induction k generalizing n s with
  | zero =>
    have hs0 : s = 0 := by
      by_contra hne
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
      have := hb a ha
      omega
    subst hs0
    simp only [Multiset.sum_zero] at hsum
    subst hsum
    exact ⟨[], by simp [partitionsList], rfl⟩
  | succ k ih =>
    let m := s.count (k + 1)
    let s' := s.filter (· ≠ k + 1)
    have hcount_s : Multiset.replicate m (k + 1) + s' = s := by
      ext a
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
      by_cases ha : a = k + 1
      · subst ha
        simp [m]
      · simp [Ne.symm ha, ha]
    have hsum' : m * (k + 1) + s'.sum = n := by
      have hc := congrArg Multiset.sum hcount_s
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hsum] at hc
      exact hc
    have hmul_le : m * (k + 1) ≤ n := by
      rw [← hsum']
      exact Nat.le_add_right _ _
    have hm_le : m < n / (k + 1) + 1 := by
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos k)]
      exact hmul_le
    have hb' : ∀ a ∈ s', 1 ≤ a ∧ a ≤ k := by
      intro a ha
      rw [Multiset.mem_filter] at ha
      have h1 := hb a ha.1
      exact ⟨h1.1, Nat.lt_succ_iff.mp (lt_of_le_of_ne h1.2 ha.2)⟩
    obtain ⟨l', hl', heq'⟩ := ih (Nat.eq_sub_of_add_eq' hsum') hb'
    refine ⟨List.replicate m (k + 1) ++ l', ?_, ?_⟩
    · simp only [partitionsList, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨m, hm_le, l', hl', rfl⟩
    · rw [← Multiset.coe_add, heq']
      simpa [coe_replicate] using hcount_s

private lemma nodup_map_ofList_partitionsList (n k : ℕ) :
    ((partitionsList n k).map Multiset.ofList).Nodup := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp [partitionsList]
    | succ n => simp [partitionsList]
  | succ k ih =>
    simp only [partitionsList, List.map_flatMap]
    rw [List.nodup_flatMap]
    refine ⟨fun m _ ↦ ?_, (List.nodup_range (n := n / (k + 1) + 1)).imp ?_⟩
    · have hinj : Function.Injective (fun s : Multiset ℕ ↦ Multiset.replicate m (k + 1) + s) :=
        fun s₁ s₂ h ↦ add_left_cancel h
      have hfun : Multiset.ofList ∘ (fun x ↦ List.replicate m (k + 1) ++ x) =
          (fun s ↦ Multiset.replicate m (k + 1) + s) ∘ Multiset.ofList := by
        ext x
        simp [← Multiset.coe_add, coe_replicate]
      rw [List.map_map, hfun, ← List.map_map]
      exact (ih _).map hinj
    · intro m₁ m₂ hne s hs₁ hs₂
      rw [List.mem_map] at hs₁ hs₂
      obtain ⟨l₁, hl₁, rfl⟩ := hs₁
      obtain ⟨l₂, hl₂, heq⟩ := hs₂
      rw [List.mem_map] at hl₁ hl₂
      obtain ⟨r₁, hr₁, rfl⟩ := hl₁
      obtain ⟨r₂, hr₂, rfl⟩ := hl₂
      have hcnt := congrArg (Multiset.count (k + 1)) heq
      have hnot1 : k + 1 ∉ r₁ := fun h ↦ by have := (partitionsList_spec hr₁).2 _ h; omega
      have hnot2 : k + 1 ∉ r₂ := fun h ↦ by have := (partitionsList_spec hr₂).2 _ h; omega
      simp only [← Multiset.coe_add, coe_replicate, Multiset.count_add,
        Multiset.count_replicate_self, Multiset.coe_count, List.count_eq_zero.mpr hnot1,
        List.count_eq_zero.mpr hnot2, add_zero] at hcnt
      exact hne hcnt.symm

private lemma mem_partitionsList_coe {n : ℕ} {s : Multiset ℕ}
    (hs : s ∈ (partitionsList n n).map Multiset.ofList) :
    s.sum = n ∧ ∀ a ∈ s, 1 ≤ a ∧ a ≤ n := by
  rw [List.mem_map] at hs
  obtain ⟨l, hl, rfl⟩ := hs
  simpa [Multiset.sum_coe] using partitionsList_spec hl

private def partProdRat (g : ℕ → ℚ) (l : List ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 =>
      partProdRat g l k * (((l.count (k + 1)).factorial : ℚ)⁻¹ * g (k + 1) ^ l.count (k + 1))

private lemma partProdRat_eq_prod (g : ℕ → ℚ) (l : List ℕ) (n : ℕ) :
    partProdRat g l n =
      ∏ k ∈ Finset.Icc 1 n,
        (((l.count k).factorial : ℚ)⁻¹ * g k ^ l.count k) := by
  induction n with
  | zero => simp [partProdRat]
  | succ n ih =>
    rw [partProdRat, ih, Finset.prod_Icc_succ_top (by omega)]

private def bernoulliEvenVal : ℕ → ℚ
  | 1 => 1 / 6
  | 2 => -1 / 30
  | 3 => 1 / 42
  | 4 => -1 / 30
  | 5 => 5 / 66
  | 6 => -691 / 2730
  | 7 => 7 / 6
  | _ => 0

private lemma bernoulliEvenVal_eq {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    bernoulliEvenVal k = bernoulli (2 * k) := by
  interval_cases k
  · simp [bernoulliEvenVal, bernoulli_two]
  · simp [bernoulliEvenVal, bernoulli_four]
  · simp [bernoulliEvenVal, bernoulli_six]
  · simp [bernoulliEvenVal, bernoulli_eight]
  · simp [bernoulliEvenVal, bernoulli_ten]
  · simp [bernoulliEvenVal, bernoulli_twelve]
  · simp [bernoulliEvenVal, bernoulli_fourteen]

private def phiURat (n : ℕ) (l : List ℕ) : ℚ :=
  (4 : ℚ) ^ n * ((2 * n + 1).factorial : ℚ) *
    partProdRat (fun k ↦ bernoulliEvenVal k / (2 * (k : ℚ) * ((2 * k).factorial : ℚ))) l n

private def phiVRat (n : ℕ) (l : List ℕ) : ℚ :=
  (4 : ℚ) ^ n * ((2 * n).factorial : ℚ) *
    partProdRat
      (fun k ↦ ((4 : ℚ) ^ k - 1) * bernoulliEvenVal k / (2 * (k : ℚ) * ((2 * k).factorial : ℚ)))
      l n

private lemma partMultiplicity_ofSums_list {n : ℕ} {l : List ℕ}
    (hs : (Multiset.ofList l).sum = n) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.partMultiplicity (Nat.Partition.ofSums n (Multiset.ofList l) hs) k = l.count k := by
  rw [TauCeti.partMultiplicity_eq_count, Nat.Partition.count_ofSums_of_ne_zero hs (by omega),
    Multiset.coe_count]

private lemma phiU_ofSums (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) (hn : n ≤ 7)
    (s : Multiset ℕ) (hs : s.sum = n) (l : List ℕ) (hl : s = Multiset.ofList l) :
    phiU R (Nat.Partition.ofSums n s hs) = algebraMap ℚ R (phiURat n l) := by
  subst hl
  rw [phiU_def, phiURat, partProdRat_eq_prod]
  congr 2
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [partMultiplicity_ofSums_list hs hk.1, bernoulliEvenVal_eq hk.1 (le_trans hk.2 hn)]

private lemma phiV_ofSums (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) (hn : n ≤ 7)
    (s : Multiset ℕ) (hs : s.sum = n) (l : List ℕ) (hl : s = Multiset.ofList l) :
    phiV R (Nat.Partition.ofSums n s hs) = algebraMap ℚ R (phiVRat n l) := by
  subst hl
  rw [phiV_def, phiVRat, partProdRat_eq_prod]
  congr 2
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [partMultiplicity_ofSums_list hs hk.1, bernoulliEvenVal_eq hk.1 (le_trans hk.2 hn)]

private lemma prod_pow_count_eq_list_map_prod {A : Type*} [CommMonoid A] (f : ℕ → A)
    (n : ℕ) : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a ∧ a ≤ n) →
    (∏ k ∈ Finset.Icc 1 n, f k ^ l.count k) = (l.map f).prod
  | [], _ => by simp
  | a :: l, hb => by
    have ha := hb a List.mem_cons_self
    have hl : ∀ b ∈ l, 1 ≤ b ∧ b ≤ n := fun b hb' ↦ hb b (List.mem_cons_of_mem a hb')
    have hih := prod_pow_count_eq_list_map_prod f n l hl
    have hsplit : (∏ k ∈ Finset.Icc 1 n, f k ^ (a :: l).count k) =
        (∏ k ∈ Finset.Icc 1 n, f k ^ l.count k) *
          ∏ k ∈ Finset.Icc 1 n, if k = a then f k else 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases h : k = a
      · subst h
        simp [pow_succ]
      · simp [h, Ne.symm h]
    rw [hsplit, hih, Finset.prod_ite_eq', ite_eq_left (Finset.mem_Icc.mpr ha),
      List.map_cons, List.prod_cons, mul_comm]

private lemma partitionEisensteinSeries_ofSums_list (R : Type*) [CommRing R] [Algebra ℚ R]
    {n : ℕ} {l : List ℕ} (hs : (Multiset.ofList l).sum = n)
    (hb : ∀ a ∈ l, 1 ≤ a ∧ a ≤ n) :
    partitionEisensteinSeries R (Nat.Partition.ofSums n (Multiset.ofList l) hs) =
      (l.map (eisensteinSeriesQ R)).prod := by
  rw [partitionEisensteinSeries_def]
  have hcongr : (∏ k ∈ Finset.Icc 1 n,
        eisensteinSeriesQ R k ^
          TauCeti.partMultiplicity (Nat.Partition.ofSums n (Multiset.ofList l) hs) k) =
      ∏ k ∈ Finset.Icc 1 n, eisensteinSeriesQ R k ^ l.count k := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [partMultiplicity_ofSums_list hs (Finset.mem_Icc.mp hk).1]
  rw [hcongr, prod_pow_count_eq_list_map_prod (eisensteinSeriesQ R) n l hb]

private noncomputable def partitionList (n : ℕ) : List n.Partition :=
  ((partitionsList n n).map Multiset.ofList).pmap
    (fun s hs ↦ Nat.Partition.ofSums n s (mem_partitionsList_coe hs).1)
    (fun _ hs ↦ hs)

private lemma mem_partitionList (n : ℕ) (μ : n.Partition) : μ ∈ partitionList n := by
  rw [partitionList, List.mem_pmap]
  obtain ⟨l, hl, heq⟩ := exists_mem_partitionsList μ.parts_sum
    (fun a ha ↦ ⟨μ.parts_pos ha, Nat.Partition.le_of_mem_parts ha⟩)
  have hmem : μ.parts ∈ (partitionsList n n).map Multiset.ofList :=
    List.mem_map.mpr ⟨l, hl, heq⟩
  refine ⟨μ.parts, hmem, ?_⟩
  ext k
  rcases eq_or_ne k 0 with rfl | hk
  · rw [Nat.Partition.count_ofSums_zero, Multiset.count_eq_zero.mpr]
    intro h0
    exact Nat.lt_irrefl 0 (μ.parts_pos h0)
  · exact Nat.Partition.count_ofSums_of_ne_zero μ.parts_sum hk

private lemma nodup_partitionList (n : ℕ) : (partitionList n).Nodup := by
  rw [partitionList]
  refine (nodup_map_ofList_partitionsList n n).pmap ?_
  intro s₁ hs₁ s₂ hs₂ heq
  rw [Nat.Partition.ext_iff, Multiset.ext] at heq
  rw [Multiset.ext]
  intro k
  rcases eq_or_ne k 0 with rfl | hk
  · have h01 : (0 : ℕ) ∉ s₁ := fun h ↦ by have := (mem_partitionsList_coe hs₁).2 0 h; omega
    have h02 : (0 : ℕ) ∉ s₂ := fun h ↦ by have := (mem_partitionsList_coe hs₂).2 0 h; omega
    rw [Multiset.count_eq_zero.mpr h01, Multiset.count_eq_zero.mpr h02]
  · have hc := heq k
    rw [Nat.Partition.count_ofSums_of_ne_zero _ hk,
      Nat.Partition.count_ofSums_of_ne_zero _ hk] at hc
    exact hc

private lemma map_pmap_eq_map {α β γ : Type*} {p : α → Prop} (g : ∀ a, p a → β)
    (f : β → γ) (h : α → γ) :
    ∀ (l : List α) (hl : ∀ a ∈ l, p a),
      (∀ a (ha : p a), a ∈ l → f (g a ha) = h a) →
      (l.pmap g hl).map f = l.map h
  | [], _, _ => rfl
  | a :: l, hl, heq => by
    simp only [List.pmap_cons, List.map_cons]
    refine congrArg₂ List.cons (heq a (hl a List.mem_cons_self) List.mem_cons_self)
      (map_pmap_eq_map g f h l (fun b hb ↦ hl b (List.mem_cons_of_mem a hb))
        (fun b hpb hb ↦ heq b hpb (List.mem_cons_of_mem a hb)))

private lemma partitionEisensteinTrace_eq_sum_partitionsList
    (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) (φ : n.Partition → R)
    (φRat : List ℕ → ℚ)
    (hφ : ∀ (l : List ℕ) (hs : (Multiset.ofList l).sum = n),
      φ (Nat.Partition.ofSums n (Multiset.ofList l) hs) = algebraMap ℚ R (φRat l)) :
    partitionEisensteinTrace R n φ =
      ((partitionsList n n).map fun l ↦
        C (algebraMap ℚ R (φRat l)) * (l.map (eisensteinSeriesQ R)).prod).sum := by
  have huniv : (Finset.univ : Finset n.Partition) = (partitionList n).toFinset := by
    ext μ
    simp [mem_partitionList]
  rw [partitionEisensteinTrace_def, huniv, List.sum_toFinset _ (nodup_partitionList n),
    partitionList]
  have hmap : (((partitionsList n n).map Multiset.ofList).pmap
        (fun s hs ↦ Nat.Partition.ofSums n s (mem_partitionsList_coe hs).1)
        (fun _ hs ↦ hs)).map (fun μ ↦ C (φ μ) * partitionEisensteinSeries R μ) =
      (partitionsList n n).map
        (fun l ↦ C (algebraMap ℚ R (φRat l)) * (l.map (eisensteinSeriesQ R)).prod) := by
    let hM : Multiset ℕ → R⟦X⟧ := fun s ↦
      if hs : s.sum = n then
        C (φ (Nat.Partition.ofSums n s hs)) *
          partitionEisensteinSeries R (Nat.Partition.ofSums n s hs)
      else 0
    have hpm : (((partitionsList n n).map Multiset.ofList).pmap
          (fun s hs ↦ Nat.Partition.ofSums n s (mem_partitionsList_coe hs).1)
          (fun _ hs ↦ hs)).map (fun μ ↦ C (φ μ) * partitionEisensteinSeries R μ) =
        ((partitionsList n n).map Multiset.ofList).map hM := by
      refine map_pmap_eq_map _ _ hM _ _ fun s hs _ ↦ ?_
      dsimp only [hM]
      split_ifs with h'
      · rfl
      · exact absurd (mem_partitionsList_coe hs).1 h'
    rw [hpm, List.map_map]
    refine List.map_congr_left fun l hl ↦ ?_
    have hsum : (Multiset.ofList l).sum = n := by
      simpa [Multiset.sum_coe] using (partitionsList_spec hl).1
    rw [Function.comp_apply]
    dsimp only [hM]
    split_ifs
    rw [hφ l hsum, partitionEisensteinSeries_ofSums_list R hsum (partitionsList_spec hl).2]
  rw [hmap]

private lemma trace_phiU_eq_list (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : n ≤ 7)
    (P : List (List ℕ)) (hP : partitionsList n n = P) :
    partitionEisensteinTrace R n (phiU R) =
      (P.map fun l ↦ C (algebraMap ℚ R (phiURat n l)) *
        (l.map (eisensteinSeriesQ R)).prod).sum := by
  rw [← hP]
  exact partitionEisensteinTrace_eq_sum_partitionsList R n (phiU R) (phiURat n)
    (fun l hs ↦ phiU_ofSums R n hn (Multiset.ofList l) hs l rfl)

private lemma trace_phiV_eq_list (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : n ≤ 7)
    (P : List (List ℕ)) (hP : partitionsList n n = P) :
    partitionEisensteinTrace R n (phiV R) =
      (P.map fun l ↦ C (algebraMap ℚ R (phiVRat n l)) *
        (l.map (eisensteinSeriesQ R)).prod).sum := by
  rw [← hP]
  exact partitionEisensteinTrace_eq_sum_partitionsList R n (phiV R) (phiVRat n)
    (fun l hs ↦ phiV_ofSums R n hn (Multiset.ofList l) hs l rfl)

private lemma const_rat_eq_mul_nat (R : Type*) [CommRing R] [Algebra ℚ R]
    (c a : ℚ) (n : ℕ) (h : a = c * n) :
    C (algebraMap ℚ R a) = C (algebraMap ℚ R c) * (n : R⟦X⟧) := by
  rw [h, map_mul, map_mul, map_natCast, map_natCast]

private lemma const_rat_eq_neg_mul_nat (R : Type*) [CommRing R] [Algebra ℚ R]
    (c a : ℚ) (n : ℕ) (h : a = -(c * n)) :
    C (algebraMap ℚ R a) = C (algebraMap ℚ R c) * -(n : R⟦X⟧) := by
  rw [h, map_neg, map_neg, map_mul, map_mul, map_natCast, map_natCast, mul_neg]

private lemma rat_mul_nat_cancel (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : ℕ) (hk : (k : ℚ) ≠ 0) {x y : R⟦X⟧} (h : (k : R⟦X⟧) * x = y) :
    x = C (algebraMap ℚ R ((k : ℚ)⁻¹)) * y := by
  have h1 : C (algebraMap ℚ R ((k : ℚ)⁻¹)) * (k : R⟦X⟧) = 1 := by
    rw [← map_natCast C k, ← map_natCast (algebraMap ℚ R) k, ← map_mul C,
      ← map_mul (algebraMap ℚ R), inv_mul_cancel₀ hk, map_one, map_one]
  calc x = (C (algebraMap ℚ R ((k : ℚ)⁻¹)) * (k : R⟦X⟧)) * x := by rw [h1, one_mul]
    _ = C (algebraMap ℚ R ((k : ℚ)⁻¹)) * ((k : R⟦X⟧) * x) := mul_assoc _ _ _
    _ = _ := by rw [h]

end PartitionEnumeration

section LowWeightExamples

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Ramanujan's formula $U_4(q) = \frac{1}{3}(5E_2^2 - 2E_4)$ (`main.tex` line 215). -/
theorem ramanujanU_two :
    ramanujanUSeries R 2 =
      C (algebraMap ℚ R (1 / 3 : ℚ)) *
        (5 * eisensteinSeriesQ R 1 ^ 2 - 2 * eisensteinSeriesQ R 2) := by
  rw [PowerSeries.ramanujanUSeries_two_eq_eisensteinSeriesQ]
  have h5 : C (algebraMap ℚ R (5 / 3 : ℚ)) = C (algebraMap ℚ R (1 / 3 : ℚ)) * 5 := by
    simpa only [Nat.cast_ofNat] using const_rat_eq_mul_nat R (1 / 3) (5 / 3) 5 (by norm_num)
  have hm2 : C (algebraMap ℚ R (2 / 3 : ℚ)) = C (algebraMap ℚ R (1 / 3 : ℚ)) * 2 := by
    simpa only [Nat.cast_ofNat] using const_rat_eq_mul_nat R (1 / 3) (2 / 3) 2 (by norm_num)
  rw [h5, hm2]
  ring

/-- Direct evaluations of $\phi_U$ on the partitions $(3^1)$, $(1^1, 2^1)$, and $(1^3)$ of $3$
(`Examples (1)`, `main.tex` line 316). -/
theorem phiU_three_values :
    phiU R (Nat.Partition.ofSums 3 {3} rfl) = algebraMap ℚ R (16 / 9 : ℚ) ∧
      phiU R (Nat.Partition.ofSums 3 {1, 2} rfl) = algebraMap ℚ R (-42 / 9 : ℚ) ∧
      phiU R (Nat.Partition.ofSums 3 {1, 1, 1} rfl) = algebraMap ℚ R (35 / 9 : ℚ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phiU_ofSums R 3 (by decide) {3} rfl [3] rfl]
    congr 1
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  · rw [phiU_ofSums R 3 (by decide) {1, 2} rfl [1, 2] rfl]
    congr 1
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  · rw [phiU_ofSums R 3 (by decide) {1, 1, 1} rfl [1, 1, 1] rfl]
    congr 1
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]

/-- `Examples (1)` (`main.tex` line 319) and Ramanujan's formula for $U_6$ (`main.tex` line 215):
$\mathrm{Tr}_3(\phi_U; q) = \frac{1}{9}(16E_6 - 42E_2 E_4 + 35E_2^3) = U_6(q)$. -/
theorem partitionEisensteinTrace_three_phiU :
    partitionEisensteinTrace R 3 (phiU R) =
      C (algebraMap ℚ R (1 / 9 : ℚ)) *
        (16 * eisensteinSeriesQ R 3 - 42 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 2 +
          35 * eisensteinSeriesQ R 1 ^ 3) ∧
      partitionEisensteinTrace R 3 (phiU R) = ramanujanUSeries R 3 := by
  have htr : partitionEisensteinTrace R 3 (phiU R) =
      C (algebraMap ℚ R (1 / 9 : ℚ)) *
        (16 * eisensteinSeriesQ R 3 - 42 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 2 +
          35 * eisensteinSeriesQ R 1 ^ 3) := by
    rw [trace_phiU_eq_list R (by decide) [[1, 1, 1], [2, 1], [3]] (by decide)]
    have hv1 : phiURat 3 [1, 1, 1] = 35 / 9 := by
      simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
      norm_num [Nat.factorial]
    have hv2 : phiURat 3 [2, 1] = -42 / 9 := by
      simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
      norm_num [Nat.factorial]
    have hv3 : phiURat 3 [3] = 16 / 9 := by
      simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
      norm_num [Nat.factorial]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
      List.sum_nil, add_zero, mul_one, hv1, hv2, hv3]
    have h35 : C (algebraMap ℚ R (35 / 9 : ℚ)) = C (algebraMap ℚ R (1 / 9 : ℚ)) * 35 := by
      simpa only [Nat.cast_ofNat] using const_rat_eq_mul_nat R (1 / 9) (35 / 9) 35 (by norm_num)
    have hm42 : C (algebraMap ℚ R (-42 / 9 : ℚ)) = C (algebraMap ℚ R (1 / 9 : ℚ)) * -42 := by
      simpa only [Nat.cast_ofNat] using
        const_rat_eq_neg_mul_nat R (1 / 9) (-42 / 9) 42 (by norm_num)
    have h16 : C (algebraMap ℚ R (16 / 9 : ℚ)) = C (algebraMap ℚ R (1 / 9 : ℚ)) * 16 := by
      simpa only [Nat.cast_ofNat] using const_rat_eq_mul_nat R (1 / 9) (16 / 9) 16 (by norm_num)
    rw [h35, hm42, h16]
    ring
  exact ⟨htr, (ramanujanU_eq_partitionEisensteinTrace R 3).symm⟩

/-- Ramanujan's formula $U_6(q) = \frac{1}{9}(35E_2^3 - 42E_2 E_4 + 16E_6)$
(`main.tex` line 215). -/
theorem ramanujanU_three :
    ramanujanUSeries R 3 =
      C (algebraMap ℚ R (1 / 9 : ℚ)) *
        (35 * eisensteinSeriesQ R 1 ^ 3 - 42 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 2 +
          16 * eisensteinSeriesQ R 3) := by
  rw [PowerSeries.ramanujanUSeries_three_eq_eisensteinSeriesQ]
  have h35 : C (algebraMap ℚ R (35 / 9 : ℚ)) = C (algebraMap ℚ R (1 / 9 : ℚ)) * 35 := by
    simpa only [Nat.cast_ofNat] using const_rat_eq_mul_nat R (1 / 9) (35 / 9) 35 (by norm_num)
  have h42 : C (algebraMap ℚ R (42 / 9 : ℚ)) = C (algebraMap ℚ R (1 / 9 : ℚ)) * 42 := by
    simpa only [Nat.cast_ofNat] using const_rat_eq_mul_nat R (1 / 9) (42 / 9) 42 (by norm_num)
  have h16 : C (algebraMap ℚ R (16 / 9 : ℚ)) = C (algebraMap ℚ R (1 / 9 : ℚ)) * 16 := by
    simpa only [Nat.cast_ofNat] using const_rat_eq_mul_nat R (1 / 9) (16 / 9) 16 (by norm_num)
  rw [h35, h42, h16]
  ring

/-- Ramanujan's formula $V_0(q) = 1$ (`main.tex` line 216). -/
theorem ramanujanV_zero : ramanujanV R 0 = 1 := by
  rw [ramanujanV_eq_partitionEisensteinTrace]
  simp [partitionEisensteinTrace_def]

/-- Ramanujan's formula $V_2(q) = E_2(q)$ (`main.tex` line 216). -/
theorem ramanujanV_one : ramanujanV R 1 = eisensteinSeriesQ R 1 := by
  rw [ramanujanV_eq_partitionEisensteinTrace, trace_phiV_eq_list R (by decide) [[1]] (by decide)]
  have hv : phiVRat 1 [1] = 1 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  simp [hv]

/-- Ramanujan's formula $V_4(q) = 3E_2^2 - 2E_4$ (`main.tex` line 216). -/
theorem ramanujanV_two :
    ramanujanV R 2 = 3 * eisensteinSeriesQ R 1 ^ 2 - 2 * eisensteinSeriesQ R 2 := by
  rw [ramanujanV_eq_partitionEisensteinTrace,
    trace_phiV_eq_list R (by decide) [[1, 1], [2]] (by decide)]
  have hv1 : phiVRat 2 [1, 1] = 3 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv2 : phiVRat 2 [2] = -2 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, add_zero, mul_one, hv1, hv2, map_neg, map_ofNat]
  ring

/-- Ramanujan's formula $V_6(q) = 15E_2^3 - 30E_2 E_4 + 16E_6$ (`main.tex` line 216). -/
theorem ramanujanV_three :
    ramanujanV R 3 =
      15 * eisensteinSeriesQ R 1 ^ 3 - 30 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 2 +
        16 * eisensteinSeriesQ R 3 := by
  rw [ramanujanV_eq_partitionEisensteinTrace,
    trace_phiV_eq_list R (by decide) [[1, 1, 1], [2, 1], [3]] (by decide)]
  have hv1 : phiVRat 3 [1, 1, 1] = 15 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv2 : phiVRat 3 [2, 1] = -30 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv3 : phiVRat 3 [3] = 16 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, add_zero, mul_one, hv1, hv2, hv3, map_neg, map_ofNat]
  ring

/-- Direct evaluations of $\phi_V$ on the five partitions of $4$ (`Examples (2)`,
`main.tex` lines 325–326). -/
theorem phiV_four_values :
    phiV R (Nat.Partition.ofSums 4 {4} rfl) = (-272 : R) ∧
      phiV R (Nat.Partition.ofSums 4 {1, 3} rfl) = (448 : R) ∧
      phiV R (Nat.Partition.ofSums 4 {2, 2} rfl) = (140 : R) ∧
      phiV R (Nat.Partition.ofSums 4 {1, 1, 2} rfl) = (-420 : R) ∧
      phiV R (Nat.Partition.ofSums 4 {1, 1, 1, 1} rfl) = (105 : R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [phiV_ofSums R 4 (by decide) {4} rfl [4] rfl]
    have hv : phiVRat 4 [4] = -272 := by
      simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
      norm_num [Nat.factorial]
    rw [hv, map_neg, map_ofNat]
  · rw [phiV_ofSums R 4 (by decide) {1, 3} rfl [1, 3] rfl]
    have hv : phiVRat 4 [1, 3] = 448 := by
      simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
      norm_num [Nat.factorial]
    rw [hv, map_ofNat]
  · rw [phiV_ofSums R 4 (by decide) {2, 2} rfl [2, 2] rfl]
    have hv : phiVRat 4 [2, 2] = 140 := by
      simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
      norm_num [Nat.factorial]
    rw [hv, map_ofNat]
  · rw [phiV_ofSums R 4 (by decide) {1, 1, 2} rfl [1, 1, 2] rfl]
    have hv : phiVRat 4 [1, 1, 2] = -420 := by
      simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
      norm_num [Nat.factorial]
    rw [hv, map_neg, map_ofNat]
  · rw [phiV_ofSums R 4 (by decide) {1, 1, 1, 1} rfl [1, 1, 1, 1] rfl]
    have hv : phiVRat 4 [1, 1, 1, 1] = 105 := by
      simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
      norm_num [Nat.factorial]
    rw [hv, map_ofNat]

/-- `Examples (2)` (`main.tex` line 330):
$\mathrm{Tr}_4(\phi_V; q) = -272 E_8 + 448 E_2 E_6 + 140 E_4^2 - 420 E_2^2 E_4 + 105 E_2^4 =
V_8(q)$. -/
theorem partitionEisensteinTrace_four_phiV :
    partitionEisensteinTrace R 4 (phiV R) =
      -272 * eisensteinSeriesQ R 4 + 448 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 3 +
        140 * eisensteinSeriesQ R 2 ^ 2 - 420 * eisensteinSeriesQ R 1 ^ 2 * eisensteinSeriesQ R 2 +
        105 * eisensteinSeriesQ R 1 ^ 4 ∧
      partitionEisensteinTrace R 4 (phiV R) = ramanujanV R 4 := by
  have htr : partitionEisensteinTrace R 4 (phiV R) =
      -272 * eisensteinSeriesQ R 4 + 448 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 3 +
        140 * eisensteinSeriesQ R 2 ^ 2 - 420 * eisensteinSeriesQ R 1 ^ 2 * eisensteinSeriesQ R 2 +
        105 * eisensteinSeriesQ R 1 ^ 4 := by
    rw [trace_phiV_eq_list R (by decide)
      [[1, 1, 1, 1], [2, 1, 1], [2, 2], [3, 1], [4]] (by decide)]
    have hv1 : phiVRat 4 [1, 1, 1, 1] = 105 := by
      simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
      norm_num [Nat.factorial]
    have hv2 : phiVRat 4 [2, 1, 1] = -420 := by
      simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
      norm_num [Nat.factorial]
    have hv3 : phiVRat 4 [2, 2] = 140 := by
      simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
      norm_num [Nat.factorial]
    have hv4 : phiVRat 4 [3, 1] = 448 := by
      simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
      norm_num [Nat.factorial]
    have hv5 : phiVRat 4 [4] = -272 := by
      simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
      norm_num [Nat.factorial]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
      List.sum_nil, add_zero, mul_one, hv1, hv2, hv3, hv4, hv5, map_neg, map_ofNat]
    ring
  exact ⟨htr, (ramanujanV_eq_partitionEisensteinTrace R 4).symm⟩

end LowWeightExamples

section WeightFourteenExamples

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The unreduced inner polynomial (with integer coefficients, representing $27 U_{14}$) in
`Examples (3)` (`main.tex` lines 337–339). -/
noncomputable def uFourteenPoly : R⟦X⟧ :=
  let e2 := eisensteinSeriesQ R 1
  let e4 := eisensteinSeriesQ R 2
  let e6 := eisensteinSeriesQ R 3
  let e8 := eisensteinSeriesQ R 4
  let e10 := eisensteinSeriesQ R 5
  let e12 := eisensteinSeriesQ R 6
  let e14 := eisensteinSeriesQ R 7
  25025 * e2 ^ 7 - 210210 * e2 ^ 5 * e4 + 420420 * e2 ^ 3 * e4 ^ 2 - 168168 * e2 * e4 ^ 3 +
    400400 * e2 ^ 4 * e6 - 960960 * e2 ^ 2 * e4 * e6 + 192192 * e4 ^ 2 * e6 +
    366080 * e2 * e6 ^ 2 - 720720 * e2 ^ 3 * e8 + 864864 * e2 * e4 * e8 - 329472 * e6 * e8 +
    1048320 * e2 ^ 2 * e10 - 419328 * e4 * e10 - 1061376 * e2 * e12 + 552960 * e14

private lemma const_mul_list_map_sum {A : Type*} [Semiring A] (c : A) {α : Type*}
    (f : α → A) : ∀ l : List α, c * (l.map f).sum = (l.map (fun x ↦ c * f x)).sum
  | [] => mul_zero c
  | a :: l => by simp [mul_add, const_mul_list_map_sum c f l]

/-- Partition Eisenstein expansion of $U_{14}(q)$ in `Examples (3)` (`main.tex` lines 336–339),
with the repaired prefactor $\frac{1}{27}$ replacing the printed $\frac{1}{405}$ typo. -/
theorem ramanujanU_seven_eq :
    ramanujanUSeries R 7 = C (algebraMap ℚ R (1 / 27 : ℚ)) * uFourteenPoly R := by
  have hinv : ((27 : ℚ)⁻¹) = (1 / 27 : ℚ) := by norm_num
  rw [← hinv]
  refine rat_mul_nat_cancel R 27 (by norm_num) ?_
  rw [ramanujanU_eq_partitionEisensteinTrace, trace_phiU_eq_list R (by decide)
    [[1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1], [2, 2, 2, 1],
     [3, 1, 1, 1, 1], [3, 2, 1, 1], [3, 2, 2], [3, 3, 1], [4, 1, 1, 1], [4, 2, 1],
     [4, 3], [5, 1, 1], [5, 2], [6, 1], [7]] (by decide)]
  rw [const_mul_list_map_sum]
  have h27 : ∀ q : ℚ, (27 : R⟦X⟧) * C (algebraMap ℚ R q) = C (algebraMap ℚ R (27 * q)) :=
    fun q ↦ by
      rw [← map_ofNat C 27, ← map_ofNat (algebraMap ℚ R) 27, ← map_mul C,
        ← map_mul (algebraMap ℚ R)]
  have hv1 : 27 * phiURat 7 [1, 1, 1, 1, 1, 1, 1] = 25025 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv2 : 27 * phiURat 7 [2, 1, 1, 1, 1, 1] = -210210 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv3 : 27 * phiURat 7 [2, 2, 1, 1, 1] = 420420 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv4 : 27 * phiURat 7 [2, 2, 2, 1] = -168168 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv5 : 27 * phiURat 7 [3, 1, 1, 1, 1] = 400400 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv6 : 27 * phiURat 7 [3, 2, 1, 1] = -960960 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv7 : 27 * phiURat 7 [3, 2, 2] = 192192 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv8 : 27 * phiURat 7 [3, 3, 1] = 366080 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv9 : 27 * phiURat 7 [4, 1, 1, 1] = -720720 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv10 : 27 * phiURat 7 [4, 2, 1] = 864864 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv11 : 27 * phiURat 7 [4, 3] = -329472 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv12 : 27 * phiURat 7 [5, 1, 1] = 1048320 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv13 : 27 * phiURat 7 [5, 2] = -419328 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv14 : 27 * phiURat 7 [6, 1] = -1061376 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv15 : 27 * phiURat 7 [7] = 552960 := by
    simp only [phiURat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  simp only [Nat.cast_ofNat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.sum_cons, List.sum_nil, add_zero, mul_one, ← mul_assoc, h27, hv1, hv2, hv3, hv4, hv5,
    hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, map_neg, map_ofNat, uFourteenPoly]
  ring

/-- Case-1 disproof of the printed $U_{14}$ prefactor $\frac{1}{405}$ (`main.tex:337`):
over any nontrivial commutative $\mathbb{Q}$-algebra, the constant terms are $1 \neq \frac{1}{15}$.
-/
theorem ramanujanU_seven_ne_printed_erratum [Nontrivial R] :
    ramanujanUSeries R 7 ≠ C (algebraMap ℚ R (1 / 405 : ℚ)) * uFourteenPoly R := by
  intro h
  have hc := congrArg constantCoeff h
  have hpoly_cc : constantCoeff (uFourteenPoly R) = (27 : R) := by
    simp only [uFourteenPoly, map_add, map_sub, map_mul, map_pow, map_ofNat,
      constantCoeff_eisensteinSeriesQ, one_pow, mul_one]
    norm_num
  rw [constantCoeff_ramanujanUSeries, map_mul, constantCoeff_C, hpoly_cc,
    ← map_ofNat (algebraMap ℚ R) 27, ← map_mul,
    show (1 / 405 : ℚ) * 27 = 1 / 15 by norm_num] at hc
  have hzero : (14 : R) = 0 := by
    have hmul15 : (15 : R) * (1 : R) = (15 : R) * algebraMap ℚ R (1 / 15 : ℚ) :=
      congrArg ((15 : R) * ·) hc
    rw [← map_ofNat (algebraMap ℚ R) 15, ← map_mul,
      show (15 : ℚ) * (1 / 15 : ℚ) = 1 by norm_num, map_one, mul_one, map_ofNat] at hmul15
    calc (14 : R) = (15 : R) - 1 := by norm_num
      _ = 1 - 1 := by rw [hmul15]
      _ = 0 := sub_self 1
  have h10 : (1 : R) = 0 := by
    calc (1 : R) = algebraMap ℚ R (1 / 14 * 14) := by norm_num
      _ = algebraMap ℚ R (1 / 14) * (14 : R) := by rw [map_mul, map_ofNat]
      _ = 0 := by rw [hzero, mul_zero]
  exact one_ne_zero h10

/-- Non-vacuity witness over $\mathbb{Q}$ for the Case-1 disproof of the printed $U_{14}$ formula
in `main.tex:337`. -/
theorem ramanujanU_seven_ne_printed_erratum_rat :
    ramanujanUSeries ℚ 7 ≠ C (1 / 405 : ℚ) * uFourteenPoly ℚ :=
  ramanujanU_seven_ne_printed_erratum ℚ

private lemma mul_eisensteinSeriesQ_six_clear
    {m a b : ℕ} (ha : (m : ℚ) * (250 / 691) = a) (hb : (m : ℚ) * (441 / 691) = b) :
    (m : R⟦X⟧) * eisensteinSeriesQ R 1 *
        (C (algebraMap ℚ R (250 / 691 : ℚ)) * eisensteinSeriesQ R 3 ^ 2 +
          C (algebraMap ℚ R (441 / 691 : ℚ)) * eisensteinSeriesQ R 2 ^ 3) =
      (a : R⟦X⟧) * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 3 ^ 2 +
        (b : R⟦X⟧) * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 2 ^ 3 := by
  have hscalar : ∀ (x : ℚ) (n : ℕ), (m : ℚ) * x = n →
      (m : R⟦X⟧) * C (algebraMap ℚ R x) = (n : R⟦X⟧) := fun x n hx ↦ by
    rw [← map_natCast C m, ← map_natCast (algebraMap ℚ R) m, ← map_mul C,
      ← map_mul (algebraMap ℚ R), hx, map_natCast, map_natCast]
  have h1 := hscalar (250 / 691) a ha
  have h2 := hscalar (441 / 691) b hb
  calc (m : R⟦X⟧) * eisensteinSeriesQ R 1 *
        (C (algebraMap ℚ R (250 / 691 : ℚ)) * eisensteinSeriesQ R 3 ^ 2 +
          C (algebraMap ℚ R (441 / 691 : ℚ)) * eisensteinSeriesQ R 2 ^ 3)
      = ((m : R⟦X⟧) * C (algebraMap ℚ R (250 / 691 : ℚ))) *
          eisensteinSeriesQ R 1 * eisensteinSeriesQ R 3 ^ 2 +
        ((m : R⟦X⟧) * C (algebraMap ℚ R (441 / 691 : ℚ))) *
          eisensteinSeriesQ R 1 * eisensteinSeriesQ R 2 ^ 3 := by ring
    _ = _ := by rw [h1, h2]

/-- Reduced expression for $U_{14}(q)$ in terms of $E_2, E_4, E_6$ (`Examples (3)`,
`main.tex` lines 350–352). -/
theorem ramanujanU_seven_reduced :
    ramanujanUSeries R 7 =
      C (algebraMap ℚ R (1 / 27 : ℚ)) *
        (-3648 * eisensteinSeriesQ R 2 ^ 2 * eisensteinSeriesQ R 3 -
          17920 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 3 ^ 2 +
          19320 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 2 ^ 3 -
          300300 * eisensteinSeriesQ R 1 ^ 3 * eisensteinSeriesQ R 2 ^ 2 +
          400400 * eisensteinSeriesQ R 1 ^ 4 * eisensteinSeriesQ R 3 -
          210210 * eisensteinSeriesQ R 1 ^ 5 * eisensteinSeriesQ R 2 +
          87360 * eisensteinSeriesQ R 1 ^ 2 * eisensteinSeriesQ R 2 * eisensteinSeriesQ R 3 +
          25025 * eisensteinSeriesQ R 1 ^ 7) := by
  rw [ramanujanU_seven_eq]
  congr 1
  rw [uFourteenPoly, eisensteinSeriesQ_four_eq, eisensteinSeriesQ_five_eq,
    eisensteinSeriesQ_six_eq, eisensteinSeriesQ_seven_eq]
  have hcl : 1061376 * eisensteinSeriesQ R 1 *
        (C (algebraMap ℚ R (250 / 691 : ℚ)) * eisensteinSeriesQ R 3 ^ 2 +
          C (algebraMap ℚ R (441 / 691 : ℚ)) * eisensteinSeriesQ R 2 ^ 3) =
      384000 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 3 ^ 2 +
        677376 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 2 ^ 3 := by
    simpa only [Nat.cast_ofNat] using
      mul_eisensteinSeriesQ_six_clear R (m := 1061376) (a := 384000) (b := 677376)
        (by norm_num) (by norm_num)
  rw [hcl]
  ring

/-- Partition Eisenstein expansion of $V_{14}(q)$ in `Examples (3)` (`main.tex` lines 340–344). -/
theorem ramanujanV_seven_eq :
    ramanujanV R 7 =
      135135 * eisensteinSeriesQ R 1 ^ 7 -
        1891890 * eisensteinSeriesQ R 1 ^ 5 * eisensteinSeriesQ R 2 +
        6306300 * eisensteinSeriesQ R 1 ^ 3 * eisensteinSeriesQ R 2 ^ 2 -
        4204200 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 2 ^ 3 +
        5045040 * eisensteinSeriesQ R 1 ^ 4 * eisensteinSeriesQ R 3 -
        20180160 * eisensteinSeriesQ R 1 ^ 2 * eisensteinSeriesQ R 2 * eisensteinSeriesQ R 3 +
        6726720 * eisensteinSeriesQ R 2 ^ 2 * eisensteinSeriesQ R 3 +
        10762752 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 3 ^ 2 -
        12252240 * eisensteinSeriesQ R 1 ^ 3 * eisensteinSeriesQ R 4 +
        24504480 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 2 * eisensteinSeriesQ R 4 -
        13069056 * eisensteinSeriesQ R 3 * eisensteinSeriesQ R 4 +
        23831808 * eisensteinSeriesQ R 1 ^ 2 * eisensteinSeriesQ R 5 -
        15887872 * eisensteinSeriesQ R 2 * eisensteinSeriesQ R 5 -
        32195072 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 6 +
        22368256 * eisensteinSeriesQ R 7 := by
  rw [ramanujanV_eq_partitionEisensteinTrace, trace_phiV_eq_list R (by decide)
    [[1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1], [2, 2, 2, 1],
     [3, 1, 1, 1, 1], [3, 2, 1, 1], [3, 2, 2], [3, 3, 1], [4, 1, 1, 1], [4, 2, 1],
     [4, 3], [5, 1, 1], [5, 2], [6, 1], [7]] (by decide)]
  have hv1 : phiVRat 7 [1, 1, 1, 1, 1, 1, 1] = 135135 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv2 : phiVRat 7 [2, 1, 1, 1, 1, 1] = -1891890 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv3 : phiVRat 7 [2, 2, 1, 1, 1] = 6306300 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv4 : phiVRat 7 [2, 2, 2, 1] = -4204200 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv5 : phiVRat 7 [3, 1, 1, 1, 1] = 5045040 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv6 : phiVRat 7 [3, 2, 1, 1] = -20180160 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv7 : phiVRat 7 [3, 2, 2] = 6726720 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv8 : phiVRat 7 [3, 3, 1] = 10762752 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv9 : phiVRat 7 [4, 1, 1, 1] = -12252240 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv10 : phiVRat 7 [4, 2, 1] = 24504480 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv11 : phiVRat 7 [4, 3] = -13069056 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv12 : phiVRat 7 [5, 1, 1] = 23831808 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv13 : phiVRat 7 [5, 2] = -15887872 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv14 : phiVRat 7 [6, 1] = -32195072 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  have hv15 : phiVRat 7 [7] = 22368256 := by
    simp only [phiVRat, partProdRat, bernoulliEvenVal, List.count_cons, List.count_nil]
    norm_num [Nat.factorial]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, add_zero, mul_one, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11,
    hv12, hv13, hv14, hv15, map_neg, map_ofNat]
  ring

/-- Reduced expression for $V_{14}(q)$ in terms of $E_2, E_4, E_6$ (`Examples (3)`,
`main.tex` lines 353–355). -/
theorem ramanujanV_seven_reduced :
    ramanujanV R 7 =
      138048 * eisensteinSeriesQ R 2 ^ 2 * eisensteinSeriesQ R 3 -
        885248 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 3 ^ 2 -
        246792 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 2 ^ 3 -
        5945940 * eisensteinSeriesQ R 1 ^ 3 * eisensteinSeriesQ R 2 ^ 2 +
        5045040 * eisensteinSeriesQ R 1 ^ 4 * eisensteinSeriesQ R 3 -
        1891890 * eisensteinSeriesQ R 1 ^ 5 * eisensteinSeriesQ R 2 +
        3651648 * eisensteinSeriesQ R 1 ^ 2 * eisensteinSeriesQ R 2 * eisensteinSeriesQ R 3 +
        135135 * eisensteinSeriesQ R 1 ^ 7 := by
  rw [ramanujanV_seven_eq, eisensteinSeriesQ_four_eq, eisensteinSeriesQ_five_eq,
    eisensteinSeriesQ_six_eq, eisensteinSeriesQ_seven_eq]
  have hcl : 32195072 * eisensteinSeriesQ R 1 *
        (C (algebraMap ℚ R (250 / 691 : ℚ)) * eisensteinSeriesQ R 3 ^ 2 +
          C (algebraMap ℚ R (441 / 691 : ℚ)) * eisensteinSeriesQ R 2 ^ 3) =
      11648000 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 3 ^ 2 +
        20547072 * eisensteinSeriesQ R 1 * eisensteinSeriesQ R 2 ^ 3 := by
    simpa only [Nat.cast_ofNat] using
      mul_eisensteinSeriesQ_six_clear R (m := 32195072) (a := 11648000) (b := 20547072)
        (by norm_num) (by norm_num)
  rw [hcl]
  ring

end WeightFourteenExamples

end Papers.arxiv_2407_08437

end
