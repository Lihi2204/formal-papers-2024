module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Masáková, Edita Pelantová,
   "Periodicity and pure periodicity in alternate base systems", arXiv:2402.01367v1,
   https://arxiv.org/abs/2402.01367v1, DOI: https://doi.org/10.1007/s40993-024-00542-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01367.PeriodicNecessity

/-!
# Pisot/Salem Periodicity Characterizations and Pure-Periodicity Necessity

This module formalizes Theorem 1 (`\label{thm:PKreczman}`), Theorem A (`\label{thm:SchmidtLepsi}`),
Lemma 9 (`\label{l:deltaAlgebraic3}`), Lemma 10 (`\label{l:deltaAlgebraic4}`), and Theorem B
(`\label{thm:necessary}`) of `main.tex` (`arXiv:2402.01367`,
Sections 1, 3, and 4).

## Main declarations

* `Papers.«arxiv-2402.01367».isPisot_or_isSalem_of_rat_eventuallyPeriodic`
* `Papers.«arxiv-2402.01367».isPisot_or_isSalem_and_mem_adjoin_of_rat_subset_altPerSet`
* `Papers.«arxiv-2402.01367».isPisot_or_isSalem_and_mem_adjoin_of_rat_subset_iInter_altPerSet`
* `Papers.«arxiv-2402.01367».altPerSet_eq_adjoin_inter_Ico_of_isPisot`
* `Papers.«arxiv-2402.01367».isAlgebraicUnit_and_not_forall_pos_of_rat_purelyPeriodic`
* `Papers.«arxiv-2402.01367».isPisotUnit_or_isSalemUnit_and_mem_adjoin_of_hasPurePeriodicity`

## Source correspondence

- `main.tex` (`arXiv:2402.01367`), Theorem 1
  (`\label{thm:PKreczman}`):
  `Papers.«arxiv-2402.01367».isPisot_or_isSalem_and_mem_adjoin_of_rat_subset_iInter_altPerSet`,
  `Papers.«arxiv-2402.01367».altPerSet_eq_adjoin_inter_Ico_of_isPisot`.
- `main.tex` (`arXiv:2402.01367`), Lemma 9
  (`\label{l:deltaAlgebraic3}`):
  `Papers.«arxiv-2402.01367».isPisot_or_isSalem_of_rat_eventuallyPeriodic`.
- `main.tex` (`arXiv:2402.01367`), Theorem A
  (`\label{thm:SchmidtLepsi}`):
  `Papers.«arxiv-2402.01367».isPisot_or_isSalem_and_mem_adjoin_of_rat_subset_altPerSet`.
- `main.tex` (`arXiv:2402.01367`), Lemma 10
  (`\label{l:deltaAlgebraic4}`):
  `Papers.«arxiv-2402.01367».isAlgebraicUnit_and_not_forall_pos_of_rat_purelyPeriodic`.
- `main.tex` (`arXiv:2402.01367`), Theorem B
  (`\label{thm:necessary}`):
  `Papers.«arxiv-2402.01367».isPisotUnit_or_isSalemUnit_and_mem_adjoin_of_hasPurePeriodicity`.
-/

public section

namespace Papers.arxiv_2402_01367

open Filter Finset Matrix Numeration Polynomial
open scoped IntermediateField ComplexOrder Topology

private lemma exists_pow_gt_of_one_lt {a : ℝ} (ha : 1 < a) (M : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ M < a ^ n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt ha) (M + 1))
  exact ⟨n₀ + 1, Nat.succ_pos n₀, by linarith [hn₀ (n₀ + 1) (Nat.le_succ n₀)]⟩

private lemma tendsto_const_div_pow_add_atTop {C a : ℝ} (ha : 1 < a) (n : ℕ) :
    Tendsto (fun m : ℕ ↦ C / a ^ (n + m)) atTop (𝓝 0) := by
  have ha0 : a ≠ 0 := (zero_lt_one.trans ha).ne'
  have h1 : Tendsto (fun m : ℕ ↦ (C / a ^ n) * (a⁻¹) ^ m) atTop (𝓝 ((C / a ^ n) * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (zero_lt_one.trans ha).le) (inv_lt_one_of_one_lt₀ ha))
  rw [mul_zero] at h1
  refine h1.congr fun m ↦ ?_
  rw [pow_add, inv_pow]
  field_simp [ha0]

private lemma sum_Ico_pow_sub_le {K r : ℕ} (hr : K ≤ r) {f : ℕ → ℝ} {M a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ u ∈ Finset.Ico K r, f u ≤ M) :
    ∑ u ∈ Finset.Ico K r, f u * a ^ (r - 1 - u) ≤ M * ∑ t ∈ Finset.range (r - K), a ^ t := by
  calc ∑ u ∈ Finset.Ico K r, f u * a ^ (r - 1 - u)
      ≤ ∑ u ∈ Finset.Ico K r, M * a ^ (r - 1 - u) :=
        Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_right (hf u hu) (pow_nonneg ha _)
    _ = M * ∑ t ∈ Finset.range (r - K), a ^ t := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun u _ ↦ r - 1 - u)
          (fun u hu ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hu; omega))
          (fun u₁ hu₁ u₂ hu₂ h ↦ by rw [Finset.mem_Ico] at hu₁ hu₂; omega)
          (fun t ht ↦ ⟨r - 1 - t, Finset.mem_Ico.mpr (by rw [Finset.mem_range] at ht; omega),
            by rw [Finset.mem_range] at ht; omega⟩)
          (fun _ _ ↦ rfl)

private lemma sum_range_pow_sub_le {s : ℕ} {f : ℕ → ℝ} {M a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ v < s, f v ≤ M) :
    ∑ v ∈ Finset.range s, f v * a ^ (s - 1 - v) ≤ M * ∑ t ∈ Finset.range s, a ^ t := by
  calc ∑ v ∈ Finset.range s, f v * a ^ (s - 1 - v)
      ≤ ∑ v ∈ Finset.range s, M * a ^ (s - 1 - v) :=
        Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right
          (hf v (Finset.mem_range.mp hv)) (pow_nonneg ha _)
    _ = M * ∑ t ∈ Finset.range s, a ^ t := by
        rw [← Finset.mul_sum, Finset.sum_range_reflect (fun t ↦ a ^ t) s]

private lemma mul_add_finVal_eq_iff {p : ℕ} [NeZero p] {u k : ℕ} {i j : Fin p} :
    u * p + i.val = k * p + j.val ↔ u = k ∧ i = j := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  rw [mul_comm u p, mul_comm k p] at h
  have hdiv := congrArg (· / p) h
  have hmod := congrArg (· % p) h
  rw [Nat.mul_add_div (NeZero.pos p), Nat.div_eq_of_lt i.isLt, add_zero,
    Nat.mul_add_div (NeZero.pos p), Nat.div_eq_of_lt j.isLt, add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mul_add_mod,
    Nat.mod_eq_of_lt j.isLt] at hmod
  exact ⟨hdiv, Fin.ext hmod⟩

private lemma exists_nonneg_bound_on_finite {S : Set ℝ} (hS : S.Finite) (f : ∀ y ∈ S, ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y (hy : y ∈ S), f y hy ≤ M := by
  classical
  obtain ⟨T, hT⟩ := hS.exists_finset_coe
  let g : ℝ → ℝ := fun y ↦ if hy : y ∈ S then max 0 (f y hy) else 0
  by_cases hne : T.Nonempty
  · refine ⟨T.sup' hne g, ?_, fun y hy ↦ ?_⟩
    · obtain ⟨y₀, hy₀⟩ := hne
      refine le_trans ?_ (Finset.le_sup' g hy₀)
      by_cases hyS : y₀ ∈ S <;> simp [g, hyS]
    · have hle := Finset.le_sup' g (Finset.mem_coe.mp (hT.symm ▸ hy))
      dsimp only [g] at hle; rw [dite_eq_left hy] at hle
      exact (le_max_right _ _).trans hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun y hy ↦ False.elim (Finset.notMem_empty y
      (hne ▸ Finset.mem_coe.mp (hT.symm ▸ hy)))⟩


private lemma aeval_mem_adjoin_rat (δ : ℝ) (P : ℤ[X]) :
    aeval δ P ∈ (ℚ⟮δ⟯ : Set ℝ) :=
  adjoin_int_subset_adjoin_rat δ (Algebra.adjoin_singleton_eq_range_aeval ℤ δ ▸ ⟨P, rfl⟩)


private lemma periodic_mul_of_periodic {x : ℕ → ℕ} {r₀ s₀ : ℕ}
    (hper : ∀ k ≥ r₀, x (k + s₀) = x k) (m : ℕ) :
    ∀ k ≥ r₀, x (k + s₀ * m) = x k := by
  induction m with
  | zero => simp
  | succ m ih => intro k hk; rw [Nat.mul_succ, ← add_assoc, hper _ (by omega), ih k hk]

private lemma exists_common_period {p : ℕ} [NeZero p] {x : Fin p → ℕ → ℕ}
    (hper : ∀ j : Fin p, IsEventuallyPeriodicSeq (x j)) (N : ℕ) :
    ∃ r s : ℕ, N < r ∧ 0 < s ∧ ∀ j : Fin p, ∀ t ≥ r * p, x j (t + s * p) = x j t := by
  choose r₀ s₀ hs₀ hper₀ using fun j ↦ (isEventuallyPeriodicSeq_iff.mp (hper j))
  let r : ℕ := (N + 1) + ∑ j : Fin p, r₀ j
  let s : ℕ := ∏ j : Fin p, s₀ j
  refine ⟨r, s, by omega, Finset.prod_pos fun j _ ↦ hs₀ j, fun j t ht ↦ ?_⟩
  obtain ⟨c, hc⟩ := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem s₀ (Finset.mem_univ j)) p
  have hrj : r₀ j ≤ r := Nat.le_trans
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) (Nat.le_add_left _ _)
  have hrp : r ≤ r * p := Nat.le_mul_of_pos_right r (NeZero.pos p)
  exact hc ▸ periodic_mul_of_periodic (hper₀ j) c t (by omega)


/-! ### 5. Pisot/Salem Property and Characterizations of `Per(B)` -/

private lemma norm_le_of_periodic_tail_eq {w z : ℂ} (hz : 1 < ‖z‖) {c : ℕ → ℂ} {M_K : ℝ}
    (hMK : 0 ≤ M_K) (hc : ∀ k, ‖c k‖ ≤ M_K) {K r s : ℕ} (hr : K < r) (hs : 1 ≤ s)
    (heq : w * z ^ r * (z ^ s - 1) =
      (z ^ s - 1) * (∑ u ∈ Finset.Ico K r, c u * z ^ (r - 1 - u)) +
        ∑ v ∈ Finset.range s, c (r + v) * z ^ (s - 1 - v)) :
    ‖w‖ ≤ (M_K / (‖z‖ - 1)) / ‖z‖ ^ K := by
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz
  have hz_sub : 0 < ‖z‖ - 1 := sub_pos.mpr hz
  have hzs_le : ‖z‖ ^ s - 1 ≤ ‖z ^ s - 1‖ := by
    have htri : ‖z ^ s‖ ≤ ‖z ^ s - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (z ^ s - 1) 1
    rw [norm_pow, norm_one] at htri; linarith
  have hzs_pos : 0 < ‖z ^ s - 1‖ := lt_of_lt_of_le (sub_pos.mpr (one_lt_pow₀ hz (by omega))) hzs_le
  have hsum1 : ‖∑ u ∈ Finset.Ico K r, c u * z ^ (r - 1 - u)‖ ≤
      M_K * ((‖z‖ ^ (r - K) - 1) / (‖z‖ - 1)) := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul, norm_pow]
    exact (sum_Ico_pow_sub_le hr.le hz_pos.le fun u _ ↦ hc u).trans (by rw [geom_sum_eq hz.ne'])
  have hsum2 : ‖∑ v ∈ Finset.range s, c (r + v) * z ^ (s - 1 - v)‖ ≤
      ‖z ^ s - 1‖ * (M_K / (‖z‖ - 1)) := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul, norm_pow]
    refine (sum_range_pow_sub_le hz_pos.le fun v _ ↦ hc (r + v)).trans ?_
    rw [geom_sum_eq hz.ne', show M_K * ((‖z‖ ^ s - 1) / (‖z‖ - 1)) =
      (‖z‖ ^ s - 1) * (M_K / (‖z‖ - 1)) by ring]
    exact mul_le_mul_of_nonneg_right hzs_le (div_nonneg hMK hz_sub.le)
  have hlhs : ‖w‖ * ‖z‖ ^ r * ‖z ^ s - 1‖ ≤
      ‖z ^ s - 1‖ * (M_K * (‖z‖ ^ (r - K) / (‖z‖ - 1))) := by
    calc ‖w‖ * ‖z‖ ^ r * ‖z ^ s - 1‖
        = ‖w * z ^ r * (z ^ s - 1)‖ := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ‖(z ^ s - 1) * ∑ u ∈ Finset.Ico K r, c u * z ^ (r - 1 - u)‖ +
            ‖∑ v ∈ Finset.range s, c (r + v) * z ^ (s - 1 - v)‖ := heq ▸ norm_add_le _ _
      _ ≤ ‖z ^ s - 1‖ * (M_K * ((‖z‖ ^ (r - K) - 1) / (‖z‖ - 1))) +
            ‖z ^ s - 1‖ * (M_K / (‖z‖ - 1)) := by
          rw [norm_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hsum1 hzs_pos.le) hsum2
      _ = ‖z ^ s - 1‖ * (M_K * (‖z‖ ^ (r - K) / (‖z‖ - 1))) := by ring
  have hcancel1 : ‖w‖ * ‖z‖ ^ r ≤ M_K * (‖z‖ ^ (r - K) / (‖z‖ - 1)) :=
    le_of_mul_le_mul_right (by linarith) hzs_pos
  have hexp : ‖z‖ ^ r = ‖z‖ ^ K * ‖z‖ ^ (r - K) := by rw [← pow_add]; congr 1; omega
  refine (le_div_iff₀ (pow_pos hz_pos K)).mpr (le_of_mul_le_mul_right ?_ (pow_pos hz_pos (r - K)))
  calc ‖w‖ * ‖z‖ ^ K * ‖z‖ ^ (r - K) = ‖w‖ * ‖z‖ ^ r := by rw [hexp]; ring
    _ ≤ M_K * (‖z‖ ^ (r - K) / (‖z‖ - 1)) := hcancel1
    _ = (M_K / (‖z‖ - 1)) * ‖z‖ ^ (r - K) := by ring

private lemma altBlockDigit_prefix_eq_ite {p : ℕ} [NeZero p] (B : Fin p → ℝ) {xm : ℕ → ℕ}
    {n m : ℕ} (hn1 : 1 ≤ n) (hp1 : ∀ t < n * p - 1, xm t = 0) (hp2 : xm (n * p - 1) = 1)
    (hp3 : ∀ t, n * p - 1 < t → t ≤ n * p - 1 + m * p → xm t = 0) {u : ℕ} (hu : u < n + m) :
    altBlockDigit B xm u = if u = n - 1 then 1 else 0 := by
  let lastIdx : Fin p := ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩
  let km : ℕ := n * p - 1
  rw [altBlockDigit_def]
  have hkm_eq : km = (n - 1) * p + lastIdx.val := by
    have hp_pos : 1 ≤ p := NeZero.pos p
    have h1 : n * p = (n - 1) * p + p := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.add_mul, one_mul]
    dsimp [km, lastIdx]; omega
  have hdig : ∀ j : Fin p, xm (u * p + j.val) =
      if u = n - 1 ∧ j = lastIdx then 1 else 0 := fun j ↦ by
    have ht_le : u * p + j.val ≤ km + m * p := by
      have : u * p + j.val < (n + m) * p :=
        (Nat.add_lt_add_left j.isLt _).trans_le
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hu)
      rw [Nat.add_mul] at this; dsimp [km]; omega
    have heq_iff : u * p + j.val = km ↔ u = n - 1 ∧ j = lastIdx :=
      hkm_eq ▸ mul_add_finVal_eq_iff
    rcases lt_trichotomy (u * p + j.val) km with hlt | heq | hgt
    · rw [ite_eq_right (mt heq_iff.mpr hlt.ne)]; exact hp1 _ hlt
    · rw [ite_eq_left (heq_iff.mp heq), heq]; exact hp2
    · rw [ite_eq_right (mt heq_iff.mpr hgt.ne')]; exact hp3 _ hgt ht_le
  simp_rw [hdig]
  by_cases hun : u = n - 1
  · subst hun; simp only [true_and, ite_true]
    have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin p)),
        ((if j = lastIdx then 1 else 0 : ℕ) : ℝ) * altWeightVec B j =
          if j = lastIdx then altWeightVec B j else 0 := fun j _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' Finset.univ lastIdx _,
      ite_eq_left (Finset.mem_univ _)]
    exact altWeightVec_last B
  · simp [hun]

private lemma norm_conjugate_le_one_of_rat_eventuallyPeriodic {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {γ : ℝ} (hγ : 0 < γ)
    (hper : ∀ q : ℚ, (q : ℝ) ∈ Set.Ico 0 γ →
      IsEventuallyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ)))
    (halg : IsAlgebraic ℚ (altProd B)) (hmem : ∀ j : Fin p, B j ∈ ℚ⟮altProd B⟯)
    {η : ℂ} (hη : η ∈ (minpoly ℚ (altProd B)).rootSet ℂ) (hne : η ≠ (altProd B : ℂ)) :
    ‖η‖ ≤ 1 := by
  let δ := altProd B
  have hδ1 : 1 < δ := hB.one_lt_altProd
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ1
  by_contra! hgt
  obtain ⟨ψ, hψ_gen⟩ := exists_algHom_of_mem_rootSet halg hη
  let gen : ℚ⟮δ⟯ := ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩
  have hψ_gen' : ψ gen = η := hψ_gen
  obtain ⟨k₀, _, hk₀_gt⟩ := exists_pow_gt_of_one_lt hδ1 (1 / γ)
  have hinv_k₀ : 1 / δ ^ k₀ < γ := (div_lt_iff₀ (pow_pos hδ_pos k₀)).mpr
    ((div_lt_iff₀ hγ).mp hk₀_gt |>.trans_eq (mul_comm _ _))
  let n₀ : ℕ := k₀ + 1
  have hex_n : ∃ n : ℕ, 1 ≤ n ∧ 1 / δ ^ (n - 1) < γ ∧ (δ : ℂ) ^ n ≠ η ^ n := by
    by_cases hpow_eq : (δ : ℂ) ^ n₀ = η ^ n₀
    · refine ⟨n₀ + 1, by omega, ?_, fun hpow_succ ↦ ?_⟩
      · simp only [Nat.add_sub_cancel]
        exact (one_div_lt_one_div_of_lt (pow_pos hδ_pos k₀)
          (pow_lt_pow_right₀ hδ1 (by omega))).trans hinv_k₀
      · have hδc_ne : (δ : ℂ) ^ n₀ ≠ 0 := pow_ne_zero n₀ (Complex.ofReal_ne_zero.mpr hδ_pos.ne')
        have hmul : (δ : ℂ) ^ n₀ * (δ : ℂ) = (δ : ℂ) ^ n₀ * η := by
          rw [← pow_succ, hpow_succ, pow_succ, hpow_eq]
        exact hne (mul_left_cancel₀ hδc_ne hmul).symm
    · exact ⟨n₀, by omega, by simpa [n₀] using hinv_k₀, hpow_eq⟩
  obtain ⟨n, hn1, hγ_n, hpow_ne⟩ := hex_n
  have hdiff_pos : 0 < ‖(1 / (δ : ℂ) ^ n) - (1 / η ^ n)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hpow_ne (inv_injective (by simpa using heq)))
  obtain ⟨M_K, hMK_nn, hMK_max⟩ := exists_nonneg_bound_on_finite (finite_altAlphabet B)
    (fun d hd ↦ max |d| ‖ψ ⟨d, altAlphabet_subset_adjoin hmem hd⟩‖)
  have hMK : ∀ d (hd : d ∈ altAlphabet B),
      |d| ≤ M_K ∧ ‖ψ ⟨d, altAlphabet_subset_adjoin hmem hd⟩‖ ≤ M_K := fun d hd ↦
    ⟨(le_max_left _ _).trans (hMK_max d hd), (le_max_right _ _).trans (hMK_max d hd)⟩
  have hbound_m : ∀ m : ℕ, 1 ≤ m →
      ‖(1 / (δ : ℂ) ^ n) - (1 / η ^ n)‖ ≤
        (M_K / (δ - 1)) / δ ^ (n + m) + (M_K / (‖η‖ - 1)) / ‖η‖ ^ (n + m) := by
    intro m _
    let km : ℕ := n * p - 1
    have hkm_succ : km + 1 = n * p := by
      have : 1 ≤ n * p := Nat.mul_pos hn1 (NeZero.pos p); omega
    obtain ⟨bm, hbm_gt, _, hbm_pref⟩ :=
      exists_Ioo_subset_Ico_with_prefix hB.isCantorBase_altSeq km (m * p)
    have ha_eq : 1 / baseProd (altSeq B) (km + 1) = 1 / δ ^ n := by
      rw [hkm_succ, baseProd_altSeq_mul_period]
    rw [ha_eq] at hbm_gt hbm_pref
    have hlt_prev : 1 / δ ^ n < 1 / δ ^ (n - 1) :=
      one_div_lt_one_div_of_lt (pow_pos hδ_pos (n - 1)) (pow_lt_pow_right₀ hδ1 (by omega))
    obtain ⟨qm, hqm_gt, hqm_lt⟩ := exists_rat_btwn (lt_min hbm_gt hlt_prev)
    have hqm_pos : 0 < (qm : ℝ) := (div_pos zero_lt_one (pow_pos hδ_pos n)).trans hqm_gt
    have hqm_lt1 : (qm : ℝ) < 1 := (hqm_lt.trans_le (min_le_right _ _)).trans_le
      ((div_le_one (pow_pos hδ_pos (n - 1))).mpr (one_le_pow₀ hδ1.le))
    obtain ⟨hp1, hp2, hp3⟩ := hbm_pref (qm : ℝ) ⟨hqm_gt.le, hqm_lt.trans_le (min_le_left _ _)⟩
    let xm : ℕ → ℕ := greedyDigit (altSeq B) (qm : ℝ)
    obtain ⟨r, s, hr_gt, hs_pos, hper_rs⟩ := exists_common_period (p := p) (x := fun _ ↦ xm)
      (fun _ ↦ hper qm ⟨hqm_pos.le, (hqm_lt.trans_le (min_le_right _ _)).trans hγ_n⟩) (n + m)
    have hval := eventuallyPeriodic_altBlockDigit_value hB
      (isCantorRep_greedyDigit hB.isCantorBase_altSeq hB.hasDivergentProd_altSeq
        ⟨hqm_pos.le, hqm_lt1.le⟩) hs_pos (hper_rs 0)
    have hD_mem : ∀ u, altBlockDigit B xm u ∈ altAlphabet B :=
      altBlockDigit_mem_altAlphabet
        (greedyDigit_lt_base hB.isCantorBase_altSeq ⟨hqm_pos.le, hqm_lt1⟩)
    have hsplit_sum : ∑ u ∈ Finset.range r, altBlockDigit B xm u * δ ^ (r - 1 - u) =
        δ ^ (r - n) + ∑ u ∈ Finset.Ico (n + m) r, altBlockDigit B xm u * δ ^ (r - 1 - u) := by
      have hunion : Finset.range r = Finset.range (n + m) ∪ Finset.Ico (n + m) r := by
        ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (n + m)) (Finset.Ico (n + m) r) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      have hcongr : ∀ u ∈ Finset.range (n + m),
          altBlockDigit B xm u * δ ^ (r - 1 - u) = if u = n - 1 then δ ^ (r - n) else 0 := by
        intro u hu
        rw [altBlockDigit_prefix_eq_ite B hn1 hp1 hp2 hp3 (Finset.mem_range.mp hu)]
        split_ifs with hun
        · subst hun; rw [one_mul]; congr 1; omega
        · simp
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' (Finset.range (n + m)) (n - 1)
        (fun _ ↦ δ ^ (r - n)), ite_eq_left (Finset.mem_range.mpr (by omega))]
    have hreal_tail : ((qm : ℝ) - 1 / δ ^ n) * δ ^ r * (δ ^ s - 1) =
        (δ ^ s - 1) * (∑ u ∈ Finset.Ico (n + m) r, altBlockDigit B xm u * δ ^ (r - 1 - u)) +
          ∑ v ∈ Finset.range s, altBlockDigit B xm (r + v) * δ ^ (s - 1 - v) := by
      have hpow_rn : (1 / δ ^ n) * δ ^ r = δ ^ (r - n) := by
        conv_lhs => rw [show r = n + (r - n) by omega, pow_add]
        field_simp [(pow_pos hδ_pos n).ne']
      calc ((qm : ℝ) - 1 / δ ^ n) * δ ^ r * (δ ^ s - 1)
          = (qm : ℝ) * δ ^ r * (δ ^ s - 1) - ((1 / δ ^ n) * δ ^ r) * (δ ^ s - 1) := by ring
        _ = (δ ^ s - 1) * (∑ u ∈ Finset.Ico (n + m) r, altBlockDigit B xm u * δ ^ (r - 1 - u)) +
            ∑ v ∈ Finset.range s, altBlockDigit B xm (r + v) * δ ^ (s - 1 - v) := by
          rw [hval, hsplit_sum, hpow_rn]; ring
    let dK : ℕ → ℚ⟮δ⟯ := fun u ↦ ⟨altBlockDigit B xm u, altAlphabet_subset_adjoin hmem (hD_mem u)⟩
    have hK_tail : ((qm : ℚ⟮δ⟯) - 1 / gen ^ n) * gen ^ r * (gen ^ s - 1) =
        (gen ^ s - 1) * (∑ u ∈ Finset.Ico (n + m) r, dK u * gen ^ (r - 1 - u)) +
          ∑ v ∈ Finset.range s, dK (r + v) * gen ^ (s - 1 - v) := by
      apply ℚ⟮δ⟯.val.injective
      simpa [gen, dK, map_sub, map_add, map_mul, map_pow, map_div₀] using hreal_tail
    have hC_δ : (((qm : ℂ) - 1 / (δ : ℂ) ^ n) * (δ : ℂ) ^ r * ((δ : ℂ) ^ s - 1)) =
        ((δ : ℂ) ^ s - 1) *
          (∑ u ∈ Finset.Ico (n + m) r, (altBlockDigit B xm u : ℂ) * (δ : ℂ) ^ (r - 1 - u)) +
        ∑ v ∈ Finset.range s, (altBlockDigit B xm (r + v) : ℂ) * (δ : ℂ) ^ (s - 1 - v) := by
      exact_mod_cast hreal_tail
    have hC_η : (((qm : ℂ) - 1 / η ^ n) * η ^ r * (η ^ s - 1)) =
        (η ^ s - 1) * (∑ u ∈ Finset.Ico (n + m) r, ψ (dK u) * η ^ (r - 1 - u)) +
        ∑ v ∈ Finset.range s, ψ (dK (r + v)) * η ^ (s - 1 - v) := by
      have hmap := congrArg ψ hK_tail
      simp only [map_sub, map_add, map_mul, map_pow, map_div₀, map_one, map_ratCast,
        map_sum, hψ_gen'] at hmap
      exact hmap
    have hδc_norm : ‖(δ : ℂ)‖ = δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    have hb1 : ‖(qm : ℂ) - 1 / (δ : ℂ) ^ n‖ ≤ (M_K / (δ - 1)) / δ ^ (n + m) := by
      have h := norm_le_of_periodic_tail_eq (z := (δ : ℂ)) (by rwa [hδc_norm]) hMK_nn
        (fun u ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact (hMK _ (hD_mem u)).1)
        hr_gt hs_pos hC_δ
      rwa [hδc_norm] at h
    have hb2 : ‖(qm : ℂ) - 1 / η ^ n‖ ≤ (M_K / (‖η‖ - 1)) / ‖η‖ ^ (n + m) :=
      norm_le_of_periodic_tail_eq hgt hMK_nn (fun u ↦ (hMK _ (hD_mem u)).2) hr_gt hs_pos hC_η
    calc ‖(1 / (δ : ℂ) ^ n) - (1 / η ^ n)‖
        = ‖((qm : ℂ) - 1 / η ^ n) - ((qm : ℂ) - 1 / (δ : ℂ) ^ n)‖ := by ring_nf
      _ ≤ ‖(qm : ℂ) - 1 / (δ : ℂ) ^ n‖ + ‖(qm : ℂ) - 1 / η ^ n‖ := by
          rw [add_comm]; exact norm_sub_le _ _
      _ ≤ (M_K / (δ - 1)) / δ ^ (n + m) + (M_K / (‖η‖ - 1)) / ‖η‖ ^ (n + m) := add_le_add hb1 hb2
  have htend : Tendsto
      (fun m : ℕ ↦ (M_K / (δ - 1)) / δ ^ (n + m) + (M_K / (‖η‖ - 1)) / ‖η‖ ^ (n + m))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_div_pow_add_atTop hδ1 n).add
      (tendsto_const_div_pow_add_atTop hgt n)
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 _ hdiff_pos)
  linarith [hbound_m (m + 1) (by omega), hm (m + 1) (by omega)]

/-- If `B : Fin p → ℝ` is an alternate base and there exists `γ > 0` such that every rational
`q ∈ [0, γ)` has an eventually periodic greedy `altSeq B`-expansion, then `altProd B` is either a
Pisot number (`TauCeti.IsPisot (altProd B)`) or a Salem number (`(altProd B).IsSalem`). -/
theorem isPisot_or_isSalem_of_rat_eventuallyPeriodic {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {γ : ℝ} (hγ : 0 < γ)
    (hper : ∀ q : ℚ, (q : ℝ) ∈ Set.Ico 0 γ →
      IsEventuallyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ))) :
    TauCeti.IsPisot (altProd B) ∨ (altProd B).IsSalem := by
  let δ := altProd B
  obtain ⟨halg, hmem⟩ := isAlgebraic_and_mem_adjoin_of_rat_eventuallyPeriodic hB hγ hper
  have hint : IsIntegral ℤ δ := isIntegral_altProd_of_rat_eventuallyPeriodic hB hγ hper
  have hconj_le : ∀ η ∈ (minpoly ℚ δ).rootSet ℂ, η ≠ (δ : ℂ) → ‖η‖ ≤ 1 := fun _ hη hne ↦
    norm_conjugate_le_one_of_rat_eventuallyPeriodic hB hγ hper halg hmem hη hne
  by_cases hex : ∃ η ∈ (minpoly ℚ δ).rootSet ℂ, ‖η‖ = 1
  · exact Or.inr (Real.isSalem_def.mpr
      ⟨hB.one_lt_altProd, Real.hasConjugatesLeOne_iff.mpr ⟨hint, hconj_le⟩, hex⟩)
  · push Not at hex
    refine Or.inl (TauCeti.isPisot_iff_rootSet_minpoly_rat.mpr
      ⟨hB.one_lt_altProd, hint, fun η hη hne ↦ lt_of_le_of_ne (hconj_le η hη hne) (hex η hη)⟩)

/-- If `B : Fin p → ℝ` is an alternate base such that every rational in `[0, 1)` belongs to
`altPerSet B`, then `altProd B` is either a Pisot number or a Salem number and
`B j ∈ ℚ⟮altProd B⟯` for every `j : Fin p`. -/
theorem isPisot_or_isSalem_and_mem_adjoin_of_rat_subset_altPerSet {p : ℕ} [NeZero p]
    {B : Fin p → ℝ} (hB : IsAlternateBase B)
    (hper : ((↑) '' (Set.univ : Set ℚ)) ∩ Set.Ico (0 : ℝ) 1 ⊆ altPerSet B) :
    (TauCeti.IsPisot (altProd B) ∨ (altProd B).IsSalem) ∧ ∀ j : Fin p, B j ∈ ℚ⟮altProd B⟯ := by
  have hper' : ∀ q : ℚ, (q : ℝ) ∈ Set.Ico (0 : ℝ) 1 →
      IsEventuallyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ)) := fun q hq ↦
    (mem_altPerSet_iff B (q : ℝ)).mp (hper ⟨⟨q, Set.mem_univ q, rfl⟩, hq⟩) |>.2
  exact ⟨isPisot_or_isSalem_of_rat_eventuallyPeriodic hB zero_lt_one hper',
    (isAlgebraic_and_mem_adjoin_of_rat_eventuallyPeriodic hB zero_lt_one hper').2⟩

/-- If `B : Fin p → ℝ` is an alternate base such that every rational in `[0, 1)` belongs to
`⋂ i : Fin p, altPerSet (altShift B i)`, then `altProd B` is either a Pisot number or a Salem
number and `B j ∈ ℚ⟮altProd B⟯` for every `j : Fin p`. -/
theorem isPisot_or_isSalem_and_mem_adjoin_of_rat_subset_iInter_altPerSet {p : ℕ} [NeZero p]
    {B : Fin p → ℝ} (hB : IsAlternateBase B)
    (hper : ((↑) '' (Set.univ : Set ℚ)) ∩ Set.Ico (0 : ℝ) 1 ⊆
      ⋂ i : Fin p, altPerSet (altShift B (i : ℕ))) :
    (TauCeti.IsPisot (altProd B) ∨ (altProd B).IsSalem) ∧ ∀ j : Fin p, B j ∈ ℚ⟮altProd B⟯ :=
  isPisot_or_isSalem_and_mem_adjoin_of_rat_subset_altPerSet hB fun _ hx ↦ by
    simpa using Set.mem_iInter.mp (hper hx) (0 : Fin p)

/-- If `B : Fin p → ℝ` is an alternate base whose fundamental product `altProd B` is a Pisot number
and `B j ∈ ℚ⟮altProd B⟯` for every `j : Fin p`, then `altPerSet B = ℚ⟮altProd B⟯ ∩ [0, 1)`. -/
theorem altPerSet_eq_adjoin_inter_Ico_of_isPisot {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (hPisot : TauCeti.IsPisot (altProd B))
    (hmem : ∀ j : Fin p, B j ∈ ℚ⟮altProd B⟯) :
    altPerSet B = (ℚ⟮altProd B⟯ : Set ℝ) ∩ Set.Ico 0 1 := by
  let δ := altProd B
  have hδ1 : 1 < δ := hB.one_lt_altProd
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ1
  ext x
  rw [mem_altPerSet_iff, Set.mem_inter_iff]
  refine ⟨fun ⟨hx_Ico, hx_per⟩ ↦ ⟨?_, hx_Ico⟩, fun ⟨hx_mem, hx_Ico⟩ ↦ ⟨hx_Ico, ?_⟩⟩
  · obtain ⟨r, s, _, hs_pos, hper_rs⟩ :=
      exists_common_period (p := p) (x := fun _ ↦ greedyDigit (altSeq B) x) (fun _ ↦ hx_per) 0
    have hval := eventuallyPeriodic_altSeq_value hB
      (isCantorRep_greedyDigit hB.isCantorBase_altSeq hB.hasDivergentProd_altSeq
        ⟨hx_Ico.1, hx_Ico.2.le⟩) hs_pos (hper_rs 0)
    have hδ_mem : δ ∈ ℚ⟮δ⟯ := IntermediateField.mem_adjoin_simple_self ℚ δ
    have hden_mem : δ ^ r * (δ ^ s - 1) ∈ ℚ⟮δ⟯ :=
      mul_mem (pow_mem hδ_mem r) (sub_mem (pow_mem hδ_mem s) (one_mem _))
    have hden_ne : δ ^ r * (δ ^ s - 1) ≠ 0 :=
      mul_ne_zero (pow_pos hδ_pos r).ne' (sub_pos.mpr (one_lt_pow₀ hδ1 hs_pos.ne')).ne'
    have hrhs_mem : (∑ i : Fin p,
        ((δ ^ s - 1) * aeval δ (altPreperiodPoly (greedyDigit (altSeq B) x) r i) +
          aeval δ (altPeriodPoly (greedyDigit (altSeq B) x) r s i)) * altWeightVec B i) ∈ ℚ⟮δ⟯ :=
      sum_mem fun i _ ↦ mul_mem
        (add_mem (mul_mem (sub_mem (pow_mem hδ_mem s) (one_mem _)) (aeval_mem_adjoin_rat δ _))
          (aeval_mem_adjoin_rat δ _))
        (altWeightVec_mem_adjoin hmem i)
    change x ∈ ℚ⟮δ⟯
    rw [show x = (x * δ ^ r * (δ ^ s - 1)) / (δ ^ r * (δ ^ s - 1)) by
      rw [mul_assoc, mul_div_cancel_right₀ x hden_ne], hval]
    exact div_mem hrhs_mem hden_mem
  · let a : ℕ → ℕ := greedyDigit (altSeq B) x
    let rem : ℕ → ℝ := fun n ↦ greedyRem (altSeq B) x (n * p)
    have hrem_Ico : ∀ n, rem n ∈ Set.Ico 0 1 := fun n ↦
      greedyRem_mem_Ico hB.isCantorBase_altSeq hx_Ico (n * p)
    have hD_mem : ∀ k, altBlockDigit B a k ∈ altAlphabet B :=
      altBlockDigit_mem_altAlphabet (greedyDigit_lt_base hB.isCantorBase_altSeq hx_Ico)
    have hrem_eq : ∀ n : ℕ,
        rem n = x * δ ^ n - ∑ k ∈ Finset.range n, altBlockDigit B a k * δ ^ (n - 1 - k) := by
      intro n
      have htel := greedyDigit_sum_range_add_rem hB.isCantorBase_altSeq x (n * p)
      rw [sum_range_mul_eq_sum_altBlockDigit hB a n, baseProd_altSeq_mul_period] at htel
      have hmul := congrArg (· * δ ^ n) htel
      rw [add_mul, div_mul_cancel₀ _ (pow_pos hδ_pos n).ne', Finset.sum_mul] at hmul
      have hsum_eq : ∑ k ∈ Finset.range n, altBlockDigit B a k / δ ^ (k + 1) * δ ^ n =
          ∑ k ∈ Finset.range n, altBlockDigit B a k * δ ^ (n - 1 - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < n := Finset.mem_range.mp hk
        conv_lhs => rw [show n = (k + 1) + (n - 1 - k) by omega, pow_add]
        field_simp [(pow_pos hδ_pos (k + 1)).ne']; ring
      rw [hsum_eq] at hmul; dsimp [rem, δ] at hmul ⊢; linarith
    let S : Set ℝ := insert x (altAlphabet B)
    have hS_fin : S.Finite := (finite_altAlphabet B).insert x
    obtain ⟨q, hq_pos, hq_mem⟩ := exists_pos_nat_mul_mem_adjoin_int hPisot.isIntegral hS_fin
      (Set.insert_subset hx_mem (altAlphabet_subset_adjoin hmem))
    have hq_rem_mem : ∀ n : ℕ, (q : ℝ) * rem n ∈ Algebra.adjoin ℤ ({δ} : Set ℝ) := fun n ↦ by
      rw [hrem_eq n, mul_sub, Finset.mul_sum]
      refine sub_mem ?_ (sum_mem fun k _ ↦ ?_)
      · rw [← mul_assoc]; exact mul_mem (hq_mem x (Set.mem_insert _ _))
          (pow_mem (Algebra.self_mem_adjoin_singleton ℤ δ) n)
      · rw [← mul_assoc]; exact mul_mem (hq_mem _ (Set.mem_insert_of_mem _ (hD_mem k)))
          (pow_mem (Algebra.self_mem_adjoin_singleton ℤ δ) _)
    have : FiniteDimensional ℚ ℚ⟮δ⟯ :=
      IntermediateField.adjoin.finiteDimensional hPisot.isIntegral.tower_top
    have hex_H_ψ : ∀ ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ, ∃ Hψ : ℝ, ∀ n : ℕ,
        ‖ψ ⟨(q : ℝ) * rem n, adjoin_int_subset_adjoin_rat δ (hq_rem_mem n)⟩‖ < Hψ := by
      intro ψ
      by_cases hψ_eq : ψ = canonicalComplexEmbedding δ
      · refine ⟨(q : ℝ) + 1, fun n ↦ ?_⟩
        rw [hψ_eq, canonicalComplexEmbedding_apply, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg q) (hrem_Ico n).1)]
        linarith [mul_lt_of_lt_one_right (Nat.cast_pos.mpr hq_pos) (hrem_Ico n).2]
      · let gen : ℚ⟮δ⟯ := ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩
        have hη_lt1 : ‖ψ gen‖ < 1 := norm_algHom_gen_lt_one_of_isPisot hPisot hψ_eq
        obtain ⟨Mψ, hMψ_nn, hMψ_le⟩ := exists_nonneg_bound_on_finite hS_fin
          (fun y hy ↦ ‖ψ ⟨(q : ℝ) * y, adjoin_int_subset_adjoin_rat δ (hq_mem y hy)⟩‖)
        let qxK : ℚ⟮δ⟯ :=
          ⟨(q : ℝ) * x, adjoin_int_subset_adjoin_rat δ (hq_mem x (Set.mem_insert x _))⟩
        let qdK : ℕ → ℚ⟮δ⟯ := fun k ↦ ⟨(q : ℝ) * altBlockDigit B a k,
          adjoin_int_subset_adjoin_rat δ (hq_mem _ (Set.mem_insert_of_mem x (hD_mem k)))⟩
        refine ⟨Mψ + Mψ / (1 - ‖ψ gen‖) + 1, fun n ↦ ?_⟩
        have hK_eq : (⟨(q : ℝ) * rem n, adjoin_int_subset_adjoin_rat δ (hq_rem_mem n)⟩ : ℚ⟮δ⟯) =
            qxK * gen ^ n - ∑ k ∈ Finset.range n, qdK k * gen ^ (n - 1 - k) := by
          apply ℚ⟮δ⟯.val.injective
          simp only [map_sub, map_mul, map_pow, map_sum]
          change (q : ℝ) * rem n = ((q : ℝ) * x) * δ ^ n -
            ∑ k ∈ Finset.range n, ((q : ℝ) * altBlockDigit B a k) * δ ^ (n - 1 - k)
          rw [hrem_eq n, mul_sub, Finset.mul_sum]
          exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        rw [hK_eq, map_sub, map_mul, map_pow, map_sum]
        have h1_le : ‖ψ qxK * (ψ gen) ^ n‖ ≤ Mψ := by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) hη_lt1.le)).trans (hMψ_le x (Set.mem_insert x _))
        have h2_le : ‖∑ k ∈ Finset.range n, ψ (qdK k * gen ^ (n - 1 - k))‖ ≤
            Mψ / (1 - ‖ψ gen‖) := by
          refine (norm_sum_le _ _).trans ?_
          simp_rw [map_mul, map_pow, norm_mul, norm_pow]
          refine (sum_range_pow_sub_le (norm_nonneg _) fun k _ ↦
            hMψ_le _ (Set.mem_insert_of_mem x (hD_mem k))).trans ?_
          rw [geom_sum_eq hη_lt1.ne n, ← neg_div_neg_eq, neg_sub, neg_sub, mul_div_assoc']
          exact div_le_div_of_nonneg_right
            (mul_le_of_le_one_right hMψ_nn (sub_le_self 1 (pow_nonneg (norm_nonneg _) n)))
            (by linarith)
        linarith [norm_sub_le (ψ qxK * (ψ gen) ^ n)
          (∑ k ∈ Finset.range n, ψ (qdK k * gen ^ (n - 1 - k)))]
    choose Hψ hHψ using hex_H_ψ
    classical
    let Fψ : Finset ℝ := (Set.finite_range Hψ).toFinset
    let H : ℝ := (insert (0 : ℝ) Fψ).max' (Finset.insert_nonempty _ _)
    have hlt_H : ∀ n : ℕ, ∀ ψ : ℚ⟮δ⟯ →ₐ[ℚ] ℂ,
        ‖ψ ⟨(q : ℝ) * rem n, adjoin_int_subset_adjoin_rat δ (hq_rem_mem n)⟩‖ < H := fun n ψ ↦
      (hHψ ψ n).trans_le (Finset.le_max' _ _
        (Finset.mem_insert_of_mem ((Set.finite_range Hψ).mem_toFinset.mpr ⟨ψ, rfl⟩)))
    have hrange_fin : (Set.range fun n : ℕ ↦ (q : ℝ) * rem n).Finite :=
      (finite_adjoin_int_of_norm_complexEmbedding_lt hPisot.isIntegral H).subset <| by
        rintro _ ⟨n, rfl⟩; exact ⟨hq_rem_mem n, hlt_H n⟩
    have : Finite (Set.range fun n : ℕ ↦ (q : ℝ) * rem n) := hrange_fin.to_subtype
    obtain ⟨n₁, n₂, hne_n, heq_qrem⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ ↦ Set.rangeFactorization (fun m : ℕ ↦ (q : ℝ) * rem m) n)
    have heq_rem : rem n₁ = rem n₂ :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq_pos.ne') (congrArg Subtype.val heq_qrem)
    obtain ⟨m₁, m₂, hm_lt, hm_eq⟩ : ∃ m₁ m₂ : ℕ, m₁ < m₂ ∧ rem m₁ = rem m₂ :=
      (lt_or_gt_of_ne hne_n).elim (fun h ↦ ⟨n₁, n₂, h, heq_rem⟩)
        (fun h ↦ ⟨n₂, n₁, h, heq_rem.symm⟩)
    rw [isEventuallyPeriodicSeq_iff]
    refine ⟨m₁ * p, (m₂ - m₁) * p, Nat.mul_pos (by omega) (NeZero.pos p), fun k hk ↦ ?_⟩
    have hk2 : k + (m₂ - m₁) * p = m₂ * p + (k - m₁ * p) := by
      have : m₁ * p + (m₂ - m₁) * p = m₂ * p := by rw [← Nat.add_mul, Nat.add_sub_of_le hm_lt.le]
      omega
    conv_lhs => rw [hk2, greedyDigit_add, shiftBase_altSeq_mul]
    conv_rhs => rw [show k = m₁ * p + (k - m₁ * p) by omega, greedyDigit_add, shiftBase_altSeq_mul]
    dsimp [rem] at hm_eq; rw [hm_eq]

/-! ### 6. Pure Periodicity Necessity: Algebraic Units and Non-Positivity of Embeddings -/

private lemma isAlgebraicUnit_altProd_of_rat_purelyPeriodic {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {γ : ℝ} (hγ : 0 < γ)
    (hpp : ∀ q : ℚ, (q : ℝ) ∈ Set.Ico 0 γ →
      IsPurelyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ)))
    (hint : IsIntegral ℤ (altProd B)) (hmem : ∀ j : Fin p, B j ∈ ℚ⟮altProd B⟯) :
    (altProd B).IsAlgebraicUnit := by
  let δ := altProd B
  have hδ_pos : 0 < δ := hB.altProd_pos
  rw [Real.isAlgebraicUnit_iff_isUnit_minpoly_coeff_zero]
  refine ⟨hint, ?_⟩
  let μ : ℤ[X] := minpoly ℤ δ
  have hμ0_ne : μ.coeff 0 ≠ 0 := by
    intro hc0
    have hrat0 : (minpoly ℚ δ).coeff 0 = 0 := by
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, coeff_map, hc0, map_zero]
    have hdvd : (X : ℚ[X]) ∣ minpoly ℚ δ := X_dvd_iff.mpr hrat0
    have heq_X : minpoly ℚ δ = X :=
      eq_of_monic_of_associated (minpoly.monic hint.tower_top) monic_X
        (associated_of_dvd_dvd
          (irreducible_X.dvd_symm (minpoly.irreducible hint.tower_top) hdvd) hdvd)
    have hδ0 : δ = 0 := by have := minpoly.aeval ℚ δ; rwa [heq_X, aeval_X] at this
    exact hδ_pos.ne' hδ0
  let Δ : ℕ := (μ.coeff 0).natAbs
  have hΔ_pos : 1 ≤ Δ := Int.natAbs_pos.mpr hμ0_ne
  by_contra hnot_unit
  have hΔ_ge2 : 2 ≤ Δ := by
    have hne1 : Δ ≠ 1 := fun h1 ↦ hnot_unit (Int.isUnit_iff_natAbs_eq.mpr h1)
    omega
  obtain ⟨q, hq_pos, hq_mem⟩ :=
    exists_pos_nat_mul_mem_adjoin_int hint (finite_altAlphabet B) (altAlphabet_subset_adjoin hmem)
  obtain ⟨n, hn1, hΔn_gt0⟩ := exists_pow_gt_of_one_lt (by exact_mod_cast hΔ_ge2 : (1 : ℝ) < Δ)
    (1 / min γ 1)
  have hΔn_gt : 1 / min γ 1 < (q : ℝ) * (Δ : ℝ) ^ n :=
    hΔn_gt0.trans_le (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq_pos))
  let x_rat : ℚ := 1 / ((q : ℚ) * (Δ : ℚ) ^ n)
  have hx_cast : (x_rat : ℝ) = 1 / ((q : ℝ) * (Δ : ℝ) ^ n) := by simp [x_rat]
  have hx_pos : 0 < (x_rat : ℝ) := by rw [hx_cast]; positivity
  have hx_lt_min : (x_rat : ℝ) < min γ 1 := by
    rw [hx_cast]
    exact (div_lt_iff₀ (by positivity)).mpr
      ((div_lt_iff₀ (lt_min hγ zero_lt_one)).mp hΔn_gt |>.trans_eq (mul_comm _ _))
  let a : ℕ → ℕ := greedyDigit (altSeq B) (x_rat : ℝ)
  obtain ⟨s, hs_pos, ha_per⟩ := isPurelyPeriodicSeq_iff.mp
    (hpp x_rat ⟨hx_pos.le, hx_lt_min.trans_le (min_le_left _ _)⟩)
  have ha_per_p : ∀ t ≥ 0 * p, a (t + s * p) = a t := fun t _ ↦
    periodic_mul_of_periodic (r₀ := 0) (fun k _ ↦ ha_per k) p t (Nat.zero_le t)
  have hval := eventuallyPeriodic_altBlockDigit_value hB
    (isCantorRep_greedyDigit hB.isCantorBase_altSeq hB.hasDivergentProd_altSeq
      ⟨hx_pos.le, (hx_lt_min.trans_le (min_le_right _ _)).le⟩) hs_pos ha_per_p
  simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add] at hval
  have hD_mem : ∀ k, altBlockDigit B a k ∈ altAlphabet B :=
    altBlockDigit_mem_altAlphabet (greedyDigit_lt_base hB.isCantorBase_altSeq
      ⟨hx_pos.le, hx_lt_min.trans_le (min_le_right _ _)⟩)
  have hex_P : ∀ k : ℕ, ∃ P : ℤ[X], aeval δ P = (q : ℝ) * altBlockDigit B a k := fun k ↦ by
    have hm := hq_mem _ (hD_mem k); rwa [Algebra.adjoin_singleton_eq_range_aeval] at hm
  choose P hP using hex_P
  let F : ℤ[X] := ∑ k ∈ Finset.range s, P k * X ^ (s - 1 - k)
  have hF_eval : aeval δ F = (q : ℝ) * ((x_rat : ℝ) * (δ ^ s - 1)) := by
    rw [hval, Finset.mul_sum]; simp only [F, map_sum, map_mul, map_pow, aeval_X]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hP k]; ring
  have hδs_eq : δ ^ s - 1 = (Δ : ℝ) ^ n * aeval δ F := by
    rw [hF_eval, hx_cast]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hΔ_ne : (Δ : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
    field_simp [hq_ne, hΔ_ne]
  let G : ℤ[X] := X ^ s - C ((Δ : ℤ) ^ n) * F - 1
  have hG_eval : aeval δ G = 0 := by
    have hmapC : aeval δ (C ((Δ : ℤ) ^ n)) = (Δ : ℝ) ^ n := by simp
    have hG_eq : aeval δ G = δ ^ s - aeval δ (C ((Δ : ℤ) ^ n)) * aeval δ F - 1 := by
      simp [G, map_sub, map_mul, map_pow, map_one, aeval_X]
    rw [hG_eq, hmapC]
    linarith [hδs_eq]
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd hint hG_eval
  have hc0 := congrArg (fun f : ℤ[X] ↦ f.coeff 0) hQ
  have hXs0 : (X ^ s : ℤ[X]).coeff 0 = 0 := by
    rw [coeff_X_pow]; exact ite_eq_right hs_pos.ne
  simp only [G, coeff_sub, hXs0, mul_coeff_zero, coeff_C_zero, coeff_one, ↓reduceIte] at hc0
  have hΔ_dvd_lhs : (Δ : ℤ) ∣ (0 - (Δ : ℤ) ^ n * F.coeff 0 - 1) := by
    rw [hc0]; exact dvd_mul_of_dvd_left (Int.natAbs_dvd.mpr dvd_rfl) (Q.coeff 0)
  have hΔ_dvd_term : (Δ : ℤ) ∣ (Δ : ℤ) ^ n * F.coeff 0 :=
    dvd_mul_of_dvd_left (dvd_pow_self (Δ : ℤ) (by omega)) _
  have hΔ_dvd_one : (Δ : ℤ) ∣ 1 := by
    have h1 : (0 - (Δ : ℤ) ^ n * F.coeff 0 - 1) + (Δ : ℤ) ^ n * F.coeff 0 = -1 := by ring
    exact dvd_neg.mp (h1 ▸ dvd_add hΔ_dvd_lhs hΔ_dvd_term)
  have hu_Δ : IsUnit (Δ : ℤ) := isUnit_of_dvd_one hΔ_dvd_one
  rw [Int.isUnit_iff] at hu_Δ
  omega

/-- If `B : Fin p → ℝ` is an alternate base and there exists `γ > 0` such that every rational
`q ∈ [0, γ)` has a purely periodic greedy `altSeq B`-expansion, then `altProd B` is an algebraic
unit, `B j ∈ ℚ⟮altProd B⟯` for every `j : Fin p`, and for every non-identical complex embedding
`ψ : ℚ⟮altProd B⟯ →ₐ[ℚ] ℂ`, not all `ψ ⟨B j, _⟩` are strictly positive in `ℂ` (`ComplexOrder`). -/
theorem isAlgebraicUnit_and_not_forall_pos_of_rat_purelyPeriodic {p : ℕ} [NeZero p]
    {B : Fin p → ℝ} (hB : IsAlternateBase B) {γ : ℝ} (hγ : 0 < γ)
    (hpp : ∀ q : ℚ, (q : ℝ) ∈ Set.Ico 0 γ →
      IsPurelyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ))) :
    (altProd B).IsAlgebraicUnit ∧
      ∃ hmem : ∀ j : Fin p, B j ∈ ℚ⟮altProd B⟯,
        ∀ ψ : ℚ⟮altProd B⟯ →ₐ[ℚ] ℂ, ψ ≠ canonicalComplexEmbedding (altProd B) →
          ¬ ∀ j : Fin p, (0 : ℂ) < ψ ⟨B j, hmem j⟩ := by
  let δ := altProd B
  have hper : ∀ q : ℚ, (q : ℝ) ∈ Set.Ico 0 γ →
      IsEventuallyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ)) :=
    fun q hq ↦ (hpp q hq).isEventuallyPeriodicSeq
  obtain ⟨halg, hmem⟩ := isAlgebraic_and_mem_adjoin_of_rat_eventuallyPeriodic hB hγ hper
  have hint : IsIntegral ℤ δ := isIntegral_altProd_of_rat_eventuallyPeriodic hB hγ hper
  have hps : TauCeti.IsPisot δ ∨ δ.IsSalem :=
    isPisot_or_isSalem_of_rat_eventuallyPeriodic hB hγ hper
  refine ⟨isAlgebraicUnit_altProd_of_rat_purelyPeriodic hB hγ hpp hint hmem, hmem,
    fun ψ hne hpos ↦ ?_⟩
  let gen : ℚ⟮δ⟯ := ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩
  have hgen_prod : gen = ∏ j : Fin p, ⟨B j, hmem j⟩ := by
    apply ℚ⟮δ⟯.val.injective; rw [map_prod]; exact altProd_def B
  let b_re : Fin p → ℝ := fun j ↦ (ψ ⟨B j, hmem j⟩).re
  have hb_pos : ∀ j, 0 < b_re j := fun j ↦ (Complex.pos_iff.mp (hpos j)).1
  have hb_eq : ∀ j, ψ ⟨B j, hmem j⟩ = (b_re j : ℂ) := fun j ↦
    Complex.ext rfl (Complex.pos_iff.mp (hpos j)).2.symm
  let r_η : ℝ := ∏ j : Fin p, b_re j
  have hr_pos : 0 < r_η := Finset.prod_pos fun j _ ↦ hb_pos j
  have hψ_gen_eq : ψ gen = (r_η : ℂ) := by rw [hgen_prod, map_prod]; simp_rw [hb_eq]; simp [r_η]
  have hr_le1 : r_η ≤ 1 := by
    have hle := norm_algHom_gen_le_one_of_isPisot_or_isSalem hps hne
    rwa [hψ_gen_eq, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hle
  have hr_lt1 : r_η < 1 := by
    rcases hps with hp | hs
    · have hlt := norm_algHom_gen_lt_one_of_isPisot hp hne
      rwa [hψ_gen_eq, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hlt
    · refine lt_of_le_of_ne hr_le1 fun heq1 ↦ ?_
      have hne1 := hs.ne_of_mem_rootSet_minpoly_of_le_one (algHom_gen_mem_rootSet halg ψ)
        (q := (1 : ℚ)) (by norm_num)
      exact hne1 (by rw [hψ_gen_eq, heq1]; simp)
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_min hγ zero_lt_one)
  let a : ℕ → ℕ := greedyDigit (altSeq B) (q : ℝ)
  obtain ⟨s, hs_pos, ha_per⟩ :=
    isPurelyPeriodicSeq_iff.mp (hpp q ⟨hq_gt.le, hq_lt.trans_le (min_le_left _ _)⟩)
  have ha_per_p : ∀ t ≥ 0 * p, a (t + s * p) = a t := fun t _ ↦
    periodic_mul_of_periodic (r₀ := 0) (fun k _ ↦ ha_per k) p t (Nat.zero_le t)
  have hval := eventuallyPeriodic_altBlockDigit_value hB
    (isCantorRep_greedyDigit hB.isCantorBase_altSeq hB.hasDivergentProd_altSeq
      ⟨hq_gt.le, (hq_lt.trans_le (min_le_right _ _)).le⟩) hs_pos ha_per_p
  simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add] at hval
  have hD_mem : ∀ k, altBlockDigit B a k ∈ altAlphabet B :=
    altBlockDigit_mem_altAlphabet
      (greedyDigit_lt_base hB.isCantorBase_altSeq ⟨hq_gt.le, hq_lt.trans_le (min_le_right _ _)⟩)
  let dK : ℕ → ℚ⟮δ⟯ := fun k ↦ ⟨altBlockDigit B a k, altAlphabet_subset_adjoin hmem (hD_mem k)⟩
  have hψ_dK_re_nn : ∀ k, 0 ≤ (ψ (dK k)).re := fun k ↦ by
    have hdK_eq : dK k =
        ∑ j : Fin p, (a (k * p + j.val) : ℚ⟮δ⟯) * ∏ i ∈ Finset.Ioi j, ⟨B i, hmem i⟩ :=
      ℚ⟮δ⟯.val.injective (by simp [dK, altWeightVec_def])
    have hψ_eq : ψ (dK k) =
        ((∑ j : Fin p, (a (k * p + j.val) : ℝ) * ∏ i ∈ Finset.Ioi j, b_re i : ℝ) : ℂ) := by
      rw [hdK_eq, map_sum]; simp_rw [map_mul, map_natCast, map_prod, hb_eq]; push_cast; rfl
    rw [hψ_eq, Complex.ofReal_re]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦ (hb_pos i).le)
  have hK_eq : (q : ℚ⟮δ⟯) * (gen ^ s - 1) = ∑ k ∈ Finset.range s, dK k * gen ^ (s - 1 - k) :=
    ℚ⟮δ⟯.val.injective (by simpa [gen, dK] using hval)
  have hC_eq := congrArg (fun z ↦ (ψ z).re) hK_eq
  have hlhs_neg : (ψ ((q : ℚ⟮δ⟯) * (gen ^ s - 1))).re < 0 := by
    rw [show ψ ((q : ℚ⟮δ⟯) * (gen ^ s - 1)) = (((q : ℝ) * (r_η ^ s - 1) : ℝ) : ℂ) by
      rw [map_mul, map_sub, map_pow, map_one, map_ratCast, hψ_gen_eq]; push_cast; rfl,
      Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg hq_gt (sub_neg.mpr (pow_lt_one₀ hr_pos.le hr_lt1 hs_pos.ne'))
  have hrhs_nn : 0 ≤ (ψ (∑ k ∈ Finset.range s, dK k * gen ^ (s - 1 - k))).re := by
    rw [map_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [show ψ (dK k * gen ^ (s - 1 - k)) = ψ (dK k) * ((r_η ^ (s - 1 - k) : ℝ) : ℂ) by
      rw [map_mul, map_pow, hψ_gen_eq]; push_cast; rfl]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg (hψ_dK_re_nn k) (pow_nonneg hr_pos.le _)
  linarith

/-- If `B : Fin p → ℝ` is an alternate base with the pure periodicity property
(`HasPurePeriodicity B`), then `altProd B` is either a Pisot unit or a Salem unit,
`B j ∈ ℚ⟮altProd B⟯` for every `j : Fin p`, and no non-identical complex embedding
`ψ : ℚ⟮altProd B⟯ →ₐ[ℚ] ℂ` maps every component `B j` to a strictly positive real number. -/
theorem isPisotUnit_or_isSalemUnit_and_mem_adjoin_of_hasPurePeriodicity {p : ℕ} [NeZero p]
    {B : Fin p → ℝ} (hB : IsAlternateBase B) (hPP : HasPurePeriodicity B) :
    ((altProd B).IsPisotUnit ∨ (altProd B).IsSalemUnit) ∧
      ∃ hmem : ∀ j : Fin p, B j ∈ ℚ⟮altProd B⟯,
        ∀ ψ : ℚ⟮altProd B⟯ →ₐ[ℚ] ℂ, ψ ≠ canonicalComplexEmbedding (altProd B) →
          ¬ ∀ j : Fin p, (0 : ℂ) < ψ ⟨B j, hmem j⟩ := by
  obtain ⟨γ, hγ, hpp⟩ := (hasPurePeriodicity_iff B).mp hPP
  have hps := isPisot_or_isSalem_of_rat_eventuallyPeriodic hB hγ
    fun q hq ↦ (hpp q hq).isEventuallyPeriodicSeq
  obtain ⟨hunit, hmem_pos⟩ := isAlgebraicUnit_and_not_forall_pos_of_rat_purelyPeriodic hB hγ hpp
  exact ⟨hps.imp (fun hp ↦ Real.isPisotUnit_def.mpr ⟨hp, hunit⟩)
    (fun hs ↦ Real.isSalemUnit_def.mpr ⟨hs, hunit⟩), hmem_pos⟩


end Papers.arxiv_2402_01367
