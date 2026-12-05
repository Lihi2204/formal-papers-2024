module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Artigue, Luis Ferrari, and Jorge
   Groisman, "Nonstandard analysis of asymptotic points of expansive systems", arXiv:2412.10201,
   https://arxiv.org/abs/2412.10201. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10201.IETSubshift
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.Basic

/-!
# Absence of Doubly-Asymptotic Pairs in the 3-IET Subshift

This module proves that when `{1, a, b}` is rationally independent over `ℤ`, the 3-interval
exchange coding subshift `ietSubshift` from Example `\ref{exampleIET}` of
`main.tex` (`arXiv:2412.10201v1`) admits no distinct doubly
asymptotic pairs (`no_doublyAsymptotic_ietSubshift`).

## Main declarations

- `Papers.«arxiv-2412.10201».no_doublyAsymptotic_ietSubshift`:
  when `{1, a, b}` is rationally independent over `ℤ`, `ietShift` has no distinct
  doubly-asymptotic pairs.

## Source correspondence

- `main.tex`, `\label{exampleIET}` (lines 724–750):
  `no_doublyAsymptotic_ietSubshift`.
-/

@[expose] public section

namespace Papers.arxiv_2412_10201

noncomputable section

open Filter Function Set Dynamics SymbolicDynamics.FullShift

/-! ### Absence of doubly-asymptotic pairs under rational independence of `{1, a, b}` -/

section NoDoublyAsymptotic

private lemma theta_L_indep {a b : ℝ}
    (hindep : ∀ k₀ k₁ k₂ : ℤ, (k₀ : ℝ) + k₁ * a + k₂ * b = 0 → k₀ = 0 ∧ k₁ = 0 ∧ k₂ = 0)
    (m n : ℤ) (h : (m : ℝ) * (1 - a) + (n : ℝ) * (1 + b - a) = 0) : m = 0 ∧ n = 0 := by
  obtain ⟨h1, _, h3⟩ := hindep (m + n) (-m - n) n (by push_cast; linarith); omega

private lemma eq_of_mem_Icc_of_sub_eq_int_mul {a b x y : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    {m : ℤ} (hsub : x - y = (m : ℝ) * (1 + b - a)) : x = y := by
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    have h2 : 1 + b - a ≤ |(m : ℝ) * (1 + b - a)| := by
      rw [abs_mul, abs_of_pos (show 0 < 1 + b - a by linarith)]
      exact le_mul_of_one_le_left (by linarith) h1
    have h3 : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    linarith [hsub ▸ h2]
  subst hm0; simp only [Int.cast_zero, zero_mul] at hsub; linarith

private lemma exists_nat_step_le (f : ℕ → ℤ) {n : ℤ} (h0 : n < f 0) (hinf : ∃ N, f N ≤ n) :
    ∃ j : ℕ, f (j + 1) ≤ n ∧ n < f j := by
  obtain ⟨N, hN⟩ := hinf; induction N with
  | zero => omega
  | succ N ih => exact if h : f N ≤ n then ih h else ⟨N, hN, not_le.mp h⟩

private lemma exists_nat_first_ne (p q : ℤ → Fin 3) (M : ℤ) (h0 : p M = q M) :
    ∀ N : ℕ, p (M + N) ≠ q (M + N) →
      ∃ t : ℕ, p (M + (t + 1 : ℕ)) ≠ q (M + (t + 1 : ℕ)) ∧ ∀ s ≤ t, p (M + s) = q (M + s)
  | 0, h => absurd (by simpa using h0) h
  | N + 1, h => by
    by_cases hall : ∀ s ≤ N, p (M + s) = q (M + s)
    · exact ⟨N, h, hall⟩
    · push Not at hall; obtain ⟨s, _, hne⟩ := hall
      exact exists_nat_first_ne p q M h0 s hne

private lemma exists_limit_orbit_of_mem_ietSubshift {a b : ℝ} {h0a : 0 < a} {hab : a < b}
    {hb1 : b < 1} (p : ietSubshift a b h0a hab hb1) :
    ∃ (u₀ : ℝ) (u : ℤ → ℝ) (m : ℤ → ℤ), u₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ k : ℤ, u k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k : ℤ, u k = u₀ + (ietStepSum p.1 k : ℝ) * (1 - a) - (m k : ℝ) * (1 + b - a)) ∧
      (∀ k : ℤ, (p.1 k = 0 → u k ∈ Set.Icc 0 a) ∧ (p.1 k = 1 → u k ∈ Set.Icc a b) ∧
        (p.1 k = 2 → u k ∈ Set.Icc b 1)) := by
  have hex : ∀ n : ℕ, ∃ x : Set.Ico (0 : ℝ) 1,
      ∀ k : ℤ, k.natAbs ≤ n → ietItinerary a b h0a hab hb1 x k = p.1 k := fun n ↦ by
    obtain ⟨_, hxU, x, rfl⟩ := mem_closure_iff.mp p.2
      (cylinder (Finset.Icc (-(n : ℤ)) (n : ℤ)) p.1) (isOpen_cylinder _ p.1) (fun _ _ ↦ rfl)
    exact ⟨x, fun k hk ↦ hxU k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
  choose xRaw hxRaw using hex
  obtain ⟨u₀, hu₀, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq
    (fun n ↦ ⟨(xRaw n).2.1, (xRaw n).2.2.le⟩ : ∀ n, (xRaw n : ℝ) ∈ Set.Icc 0 1)
  let xSeq : ℕ → Set.Ico (0 : ℝ) 1 := fun n ↦ xRaw (φ n)
  have hxSeq : ∀ n : ℕ, ∀ k : ℤ, k.natAbs ≤ n →
      ietItinerary a b h0a hab hb1 (xSeq n) k = p.1 k := fun n k hk ↦
    hxRaw (φ n) k (hk.trans (hφ_mono.id_le n))
  have hchoose_m : ∀ k : ℤ, ∃ m_k : ℤ, ∀ᶠ n in Filter.atTop,
      ((ietEquiv a b h0a hab hb1 ^ k) (xSeq n) : ℝ) =
        (xSeq n : ℝ) + (ietStepSum p.1 k : ℝ) * (1 - a) - (m_k : ℝ) * (1 + b - a) := fun k ↦ by
    have hsum_ev : ∀ᶠ n in Filter.atTop,
        ietStepSum (ietItinerary a b h0a hab hb1 (xSeq n)) k = ietStepSum p.1 k :=
      Filter.eventually_atTop.mpr ⟨k.natAbs, fun n hn ↦
        ietStepSum_eq_of_eq_on_abs_le fun j hj ↦ hxSeq n j (hj.trans hn)⟩
    have hclose_ev : ∀ᶠ n in Filter.atTop, |(xSeq n : ℝ) - u₀| < (1 + b - a - 1) / 3 :=
      hφ_tend.eventually (Metric.ball_mem_nhds u₀ (by linarith))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hsum_ev.and hclose_ev)
    obtain ⟨m_N, hm_N⟩ := ietEquiv_zpow_cocycle a b h0a hab hb1 (xSeq N) k
    rw [(hN N le_rfl).1] at hm_N
    refine ⟨-m_N, Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
    obtain ⟨m_n, hm_n⟩ := ietEquiv_zpow_cocycle a b h0a hab hb1 (xSeq n) k
    rw [(hN n hn).1] at hm_n
    have hsame : m_n = m_N := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |((m_n - m_N : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
      have hL : 1 + b - a ≤ |((m_n - m_N : ℤ) : ℝ) * (1 + b - a)| := by
        rw [abs_mul, abs_of_pos (show 0 < 1 + b - a by linarith)]
        exact le_mul_of_one_le_left (by linarith) h1
      have hexp : ((m_n - m_N : ℤ) : ℝ) * (1 + b - a) =
          (((ietEquiv a b h0a hab hb1 ^ k) (xSeq n) : ℝ) -
            ((ietEquiv a b h0a hab hb1 ^ k) (xSeq N) : ℝ)) - ((xSeq n : ℝ) - (xSeq N : ℝ)) := by
        push_cast; rw [sub_mul]; linarith
      have hx_diff : |(xSeq n : ℝ) - (xSeq N : ℝ)| ≤
          |(xSeq n : ℝ) - u₀| + |(xSeq N : ℝ) - u₀| := by
        rw [abs_sub_comm (xSeq N : ℝ) u₀]; simpa using abs_sub_le (xSeq n : ℝ) u₀ (xSeq N : ℝ)
      have hy_diff : |((ietEquiv a b h0a hab hb1 ^ k) (xSeq n) : ℝ) -
          ((ietEquiv a b h0a hab hb1 ^ k) (xSeq N) : ℝ)| ≤ 1 := by
        have hyn := ((ietEquiv a b h0a hab hb1 ^ k) (xSeq n)).2
        have hyN := ((ietEquiv a b h0a hab hb1 ^ k) (xSeq N)).2
        exact abs_le.mpr ⟨by linarith [hyn.1, hyN.2], by linarith [hyn.2, hyN.1]⟩
      have htot := abs_sub (((ietEquiv a b h0a hab hb1 ^ k) (xSeq n) : ℝ) -
          ((ietEquiv a b h0a hab hb1 ^ k) (xSeq N) : ℝ)) ((xSeq n : ℝ) - (xSeq N : ℝ))
      rw [← hexp] at htot; linarith [(hN n hn).2, (hN N le_rfl).2]
    subst hsame; push_cast; linarith
  choose m hm using hchoose_m
  let u : ℤ → ℝ := fun k ↦ u₀ + (ietStepSum p.1 k : ℝ) * (1 - a) - (m k : ℝ) * (1 + b - a)
  have hu_tend : ∀ k : ℤ, Tendsto (fun n ↦ ((ietEquiv a b h0a hab hb1 ^ k) (xSeq n) : ℝ))
      atTop (nhds (u k)) := fun k ↦
    ((hφ_tend.add tendsto_const_nhds).sub tendsto_const_nhds).congr'
      ((hm k).mono fun _ h ↦ h.symm)
  refine ⟨u₀, u, m, hu₀, fun k ↦ ⟨ge_of_tendsto (hu_tend k) (Eventually.of_forall fun n ↦
      ((ietEquiv a b h0a hab hb1 ^ k) (xSeq n)).2.1), le_of_tendsto (hu_tend k)
      (Eventually.of_forall fun n ↦ ((ietEquiv a b h0a hab hb1 ^ k) (xSeq n)).2.2.le)⟩,
    fun _ ↦ rfl, fun k ↦ ?_⟩
  have hsym : ∀ᶠ n in Filter.atTop,
      ietSymbol a b (((ietEquiv a b h0a hab hb1 ^ k) (xSeq n) : Set.Ico (0 : ℝ) 1) : ℝ) = p.1 k :=
    Filter.eventually_atTop.mpr ⟨k.natAbs, fun n hn ↦ hxSeq n k hn⟩
  refine ⟨fun hp0 ↦ ⟨ge_of_tendsto (hu_tend k) (Eventually.of_forall fun n ↦
      ((ietEquiv a b h0a hab hb1 ^ k) (xSeq n)).2.1), le_of_tendsto (hu_tend k)
      (hsym.mono fun _ h ↦ (ietSymbol_eq_zero_iff.mp (h.trans hp0)).le)⟩,
    fun hp1 ↦ ⟨ge_of_tendsto (hu_tend k) (hsym.mono fun _ h ↦
        (ietSymbol_eq_one_iff.mp (h.trans hp1)).1), le_of_tendsto (hu_tend k)
      (hsym.mono fun _ h ↦ (ietSymbol_eq_one_iff.mp (h.trans hp1)).2.le)⟩,
    fun hp2 ↦ ⟨ge_of_tendsto (hu_tend k) (hsym.mono fun _ h ↦
        (ietSymbol_eq_two_iff hab.le).mp (h.trans hp2)), le_of_tendsto (hu_tend k)
      (Eventually.of_forall fun n ↦ ((ietEquiv a b h0a hab hb1 ^ k) (xSeq n)).2.2.le)⟩⟩

private lemma step_value_of_one_gap {a b : ℝ} {h0a : 0 < a} (hab : a < b) {hb1 : b < 1}
    {q : ietSubshift a b h0a hab hb1} {v₀ : ℝ} {v : ℤ → ℝ} {m' : ℤ → ℤ}
    (hv_Icc : ∀ k : ℤ, v k ∈ Set.Icc (0 : ℝ) 1)
    (hv_eq : ∀ k : ℤ, v k = v₀ + (ietStepSum q.1 k : ℝ) * (1 - a) - (m' k : ℝ) * (1 + b - a))
    (hv_sym : ∀ k : ℤ, (q.1 k = 0 → v k ∈ Set.Icc 0 a) ∧
      (q.1 k = 1 → v k ∈ Set.Icc a b) ∧ (q.1 k = 2 → v k ∈ Set.Icc b 1))
    {k n r : ℤ} (hkle : ietStepSum q.1 k ≤ n) (hkgt : n < ietStepSum q.1 (k + 1))
    (hw : v₀ + (n : ℝ) * (1 - a) - (r : ℝ) * (1 + b - a) ∈ Set.Ioo (0 : ℝ) 1) :
    ietStepSum q.1 k = n ∧ v k = v₀ + (n : ℝ) * (1 - a) - (r : ℝ) * (1 + b - a) := by
  let w : ℝ := v₀ + (n : ℝ) * (1 - a) - (r : ℝ) * (1 + b - a)
  have hdiff := ietStepSum_add_one q.1 k; have hwt_le := ietWeight_le_two (q.1 k)
  rcases eq_or_lt_of_le hkle with heq | hlt
  · exact ⟨heq, eq_of_mem_Icc_of_sub_eq_int_mul hab (hv_Icc k) ⟨hw.1.le, hw.2.le⟩
      (m := r - m' k) (by rw [hv_eq k, heq]; push_cast; ring)⟩
  · have hwt2 : ietWeight (q.1 k) = 2 := by omega
    have hq1 : q.1 k = 1 := by
      have hfin : (q.1 k).1 < 3 := (q.1 k).2
      interval_cases hv : (q.1 k).1
      · have hq0 : q.1 k = 0 := Fin.ext hv; rw [hq0, ietWeight_zero] at hwt2; omega
      · exact Fin.ext hv
      · have hq2 : q.1 k = 2 := Fin.ext hv; rw [hq2, ietWeight_two] at hwt2; omega
    have hv_mem := (hv_sym k).2.1 hq1
    have hdiff_L : (v k + (1 - a)) - w = ((r - m' k : ℤ) : ℝ) * (1 + b - a) := by
      simp only [w]; rw [hv_eq k, show n = ietStepSum q.1 k + 1 by omega]; push_cast; ring
    have hL_pos : 0 < 1 + b - a := by linarith
    have hint_gt : (0 : ℝ) < (r - m' k : ℤ) := by
      nlinarith [show 0 < (v k + (1 - a)) - w by linarith [hv_mem.1, hw.2]]
    have hint_lt : ((r - m' k : ℤ) : ℝ) < 1 := by
      nlinarith [show (v k + (1 - a)) - w < 1 + b - a by linarith [hv_mem.2, hw.1]]
    have hbot : (0 : ℤ) < r - m' k := by exact_mod_cast hint_gt
    have htop : r - m' k < (1 : ℤ) := by exact_mod_cast hint_lt
    omega

private lemma open_arc_contradiction {a b u w δ : ℝ} (h0a : 0 < a) (hab : a < b)
    (hu : u ∈ Set.Icc (0 : ℝ) a) (hw : max 0 (a - δ) < w ∧ w < min a (1 + b - a - δ))
    {z : ℤ} (hdiff : (w + δ) - u = (z : ℝ) * (1 + b - a)) : False := by
  have hL_pos : 0 < 1 + b - a := by linarith
  have hwd_gt_a : a < w + δ := by linarith [le_max_right (0 : ℝ) (a - δ), hw.1]
  have hwd_lt_L : w + δ < 1 + b - a := by linarith [min_le_right a (1 + b - a - δ), hw.2]
  have hdiff_lt : |(w + δ) - u| < 1 + b - a :=
    abs_lt.mpr ⟨by linarith [hu.2, h0a], by linarith [hu.1, hwd_lt_L]⟩
  have hz0 : z = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |((z : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    have h2 : 1 + b - a ≤ |((z : ℤ) : ℝ) * (1 + b - a)| := by
      rw [abs_mul, abs_of_pos hL_pos]; exact le_mul_of_one_le_left hL_pos.le h1
    rw [← hdiff] at h2; linarith
  rw [hz0, Int.cast_zero, zero_mul] at hdiff; linarith [hu.2]

private lemma q_zero_of_v_lt_a {a b : ℝ} (hab : a < b) {q : ℤ → Fin 3} {v : ℤ → ℝ}
    (hv_sym : ∀ k : ℤ, (q k = 0 → v k ∈ Set.Icc 0 a) ∧ (q k = 1 → v k ∈ Set.Icc a b) ∧
      (q k = 2 → v k ∈ Set.Icc b 1)) {k : ℤ} (hvk : v k < a) : q k = 0 := by
  have hfin : (q k).1 < 3 := (q k).2
  interval_cases hv : (q k).1
  · exact Fin.ext hv
  · linarith [((hv_sym k).2.1 (Fin.ext hv)).1]
  · linarith [((hv_sym k).2.2 (Fin.ext hv)).1]

private lemma agree_neg_and_pos_forces_sync {a b : ℝ} (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hindep : ∀ k₀ k₁ k₂ : ℤ, (k₀ : ℝ) + k₁ * a + k₂ * b = 0 → k₀ = 0 ∧ k₁ = 0 ∧ k₂ = 0)
    {p q : ietSubshift a b h0a hab hb1} (hneg : ∀ k < 0, p.1 k = q.1 k)
    {M : ℤ} (hpos : ∀ k ≥ M, p.1 k = q.1 k)
    {u₀ v₀ : ℝ} {u v : ℤ → ℝ} {m m' : ℤ → ℤ}
    (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1)
    (hv_Icc : ∀ k : ℤ, v k ∈ Set.Icc (0 : ℝ) 1)
    (hu_eq : ∀ k : ℤ, u k = u₀ + (ietStepSum p.1 k : ℝ) * (1 - a) - (m k : ℝ) * (1 + b - a))
    (hv_eq : ∀ k : ℤ, v k = v₀ + (ietStepSum q.1 k : ℝ) * (1 - a) - (m' k : ℝ) * (1 + b - a))
    (hu_sym : ∀ k : ℤ, (p.1 k = 0 → u k ∈ Set.Icc 0 a) ∧
      (p.1 k = 1 → u k ∈ Set.Icc a b) ∧ (p.1 k = 2 → u k ∈ Set.Icc b 1))
    (hv_sym : ∀ k : ℤ, (q.1 k = 0 → v k ∈ Set.Icc 0 a) ∧
      (q.1 k = 1 → v k ∈ Set.Icc a b) ∧ (q.1 k = 2 → v k ∈ Set.Icc b 1)) :
    u₀ = v₀ ∧ ietStepSum p.1 M = ietStepSum q.1 M := by
  let L : ℝ := 1 + b - a; have hL_pos : 0 < L := by simp only [L]; linarith
  have huv₀ : u₀ = v₀ := by
    by_contra hne
    let r_δ : ℤ := ⌊(u₀ - v₀) / L⌋; let δ : ℝ := (u₀ - v₀) - (r_δ : ℝ) * L
    have hδ0 : 0 ≤ δ := by linarith [(le_div_iff₀ hL_pos).mp (Int.floor_le ((u₀ - v₀) / L))]
    have hδL : δ < L := by linarith [(div_lt_iff₀ hL_pos).mp (Int.lt_floor_add_one ((u₀ - v₀) / L))]
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0
      (fun h0 ↦ hne (eq_of_mem_Icc_of_sub_eq_int_mul hab hu₀ hv₀ (by linarith)))
    have hcd : max 0 (a - δ) < min a (L - δ) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨h0a, sub_pos.mpr hδL⟩, ⟨by linarith, by linarith⟩⟩
    have hind_neg : ∀ m₁ n₁ : ℤ, (m₁ : ℝ) * (-(1 - a)) + (n₁ : ℝ) * L = 0 → m₁ = 0 ∧ n₁ = 0 :=
      fun m₁ n₁ h ↦ by have := theta_L_indep hindep (-m₁) n₁ (by push_cast; linarith); omega
    obtain ⟨n₀, r₀, hn₀_low, hn₀_high⟩ :=
      irrational_rotation_mem_Ioo hL_pos hind_neg hcd (v₀ - (1 - a))
    let n : ℤ := -((n₀ + 1 : ℕ) : ℤ); let w : ℝ := v₀ + (n : ℝ) * (1 - a) - (r₀ : ℝ) * L
    have hw_eq : w = (v₀ - (1 - a)) + (n₀ : ℝ) * (-(1 - a)) - (r₀ : ℝ) * L := by
      simp only [w, n]; push_cast; ring
    have hwc := hw_eq ▸ hn₀_low; have hwd := hw_eq ▸ hn₀_high
    have hw_Ioo : w ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(le_max_left _ _).trans_lt hwc, (hwd.trans_le (min_le_left _ _)).trans (hab.trans hb1)⟩
    obtain ⟨j, hj_le, hj_gt⟩ := exists_nat_step_le (fun t ↦ ietStepSum q.1 (-(t : ℤ)))
      (n := n) (by dsimp only [n]; simp; omega)
      ⟨n.natAbs + 1, (ietStepSum_neg_le_neg q.1 _).trans (by omega)⟩
    let k : ℤ := -((j + 1 : ℕ) : ℤ)
    obtain ⟨hsum_eq, hvk⟩ := step_value_of_one_gap hab hv_Icc hv_eq hv_sym hj_le
      (by rwa [show k + 1 = -(j : ℤ) by omega]) hw_Ioo
    have hqk0 := q_zero_of_v_lt_a hab hv_sym (by rw [hvk]; exact hwd.trans_le (min_le_left _ _))
    exact open_arc_contradiction h0a hab ((hu_sym k).1 ((hneg k (by omega)).trans hqk0)) ⟨hwc, hwd⟩
      (z := m k - r₀ - r_δ) (by
        rw [hu_eq k, ietStepSum_eq_of_eq_neg hneg (by omega), hsum_eq]
        dsimp only [w, δ, L]; push_cast; ring)
  refine ⟨huv₀, ?_⟩; by_contra hΔ_ne
  let Δ : ℤ := ietStepSum p.1 M - ietStepSum q.1 M
  let r_δ : ℤ := ⌊(Δ : ℝ) * (1 - a) / L⌋; let δ : ℝ := (Δ : ℝ) * (1 - a) - (r_δ : ℝ) * L
  have hδ0 : 0 ≤ δ := by linarith [(le_div_iff₀ hL_pos).mp (Int.floor_le ((Δ : ℝ) * (1 - a) / L))]
  have hδL : δ < L := by
    linarith [(div_lt_iff₀ hL_pos).mp (Int.lt_floor_add_one ((Δ : ℝ) * (1 - a) / L))]
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (fun h0 ↦ by
    have := theta_L_indep hindep Δ (-r_δ) (by push_cast; linarith)
    exact sub_ne_zero.mpr hΔ_ne this.1)
  have hcd : max 0 (a - δ) < min a (L - δ) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨h0a, sub_pos.mpr hδL⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨n₀, r₀, hwc, hwd⟩ := irrational_rotation_mem_Ioo hL_pos (theta_L_indep hindep) hcd
    (v₀ + (ietStepSum q.1 M : ℝ) * (1 - a))
  let n : ℤ := ietStepSum q.1 M + (n₀ : ℤ); let w : ℝ := v₀ + (n : ℝ) * (1 - a) - (r₀ : ℝ) * L
  have hw_eq : w = (v₀ + (ietStepSum q.1 M : ℝ) * (1 - a)) + (n₀ : ℝ) * (1 - a) - (r₀ : ℝ) * L := by
    simp only [w, n]; push_cast; ring
  rw [← hw_eq] at hwc hwd
  have hw_Ioo : w ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(le_max_left _ _).trans_lt hwc, (hwd.trans_le (min_le_left _ _)).trans (hab.trans hb1)⟩
  obtain ⟨j, hj_le, hj_gt⟩ := exists_nat_step_le (fun t ↦ -ietStepSum q.1 (M + (t : ℤ)))
    (n := -n - 1) (by dsimp only [n]; simp)
    ⟨n₀ + 1, by have := ietStepSum_add_ge q.1 M (n₀ + 1); dsimp only [n]; omega⟩
  obtain ⟨hsum_eq, hvk⟩ := step_value_of_one_gap hab hv_Icc hv_eq hv_sym (k := M + (j : ℤ))
    (by omega) (by rw [show M + (j : ℤ) + 1 = M + ((j + 1 : ℕ) : ℤ) by omega]; omega) hw_Ioo
  have hqk0 := q_zero_of_v_lt_a hab hv_sym (by rw [hvk]; exact hwd.trans_le (min_le_left _ _))
  have hsum_p : ietStepSum p.1 (M + (j : ℤ)) = n + Δ := by
    have := ietStepSum_sub_eq_of_eq_ge hpos (by omega : M ≤ M + (j : ℤ)); dsimp only [Δ]; omega
  exact open_arc_contradiction h0a hab ((hu_sym (M + (j : ℤ))).1 ((hpos _ (by omega)).trans hqk0))
    ⟨hwc, hwd⟩ (z := m (M + (j : ℤ)) - r₀ - r_δ) (by
      rw [hu_eq _, hsum_p, huv₀]; dsimp only [w, δ, L]; push_cast; ring)

private lemma orbit_avoid_a_b_from_a {a b : ℝ}
    (hindep : ∀ k₀ k₁ k₂ : ℤ, (k₀ : ℝ) + k₁ * a + k₂ * b = 0 → k₀ = 0 ∧ k₁ = 0 ∧ k₂ = 0)
    {s : ℤ} (hs : 2 ≤ s) (r : ℤ) :
    a + (s : ℝ) * (1 - a) - (r : ℝ) * (1 + b - a) ≠ a ∧
      a + (s : ℝ) * (1 - a) - (r : ℝ) * (1 + b - a) ≠ b :=
  ⟨fun h ↦ by obtain ⟨h1, _, h3⟩ := hindep (s - r) (-s + r) (-r) (by push_cast; linarith); omega,
   fun h ↦ by
     obtain ⟨h1, h2, h3⟩ := hindep (s - r) (1 - s + r) (-r - 1) (by push_cast; linarith); omega⟩

private lemma orbit_avoid_a_b_from_b {a b : ℝ}
    (hindep : ∀ k₀ k₁ k₂ : ℤ, (k₀ : ℝ) + k₁ * a + k₂ * b = 0 → k₀ = 0 ∧ k₁ = 0 ∧ k₂ = 0)
    {s : ℤ} (hs : 2 ≤ s) (r : ℤ) :
    b + (s : ℝ) * (1 - a) - (r : ℝ) * (1 + b - a) ≠ a ∧
      b + (s : ℝ) * (1 - a) - (r : ℝ) * (1 + b - a) ≠ b :=
  ⟨fun h ↦ by
     obtain ⟨h1, h2, h3⟩ := hindep (s - r) (-1 - s + r) (1 - r) (by push_cast; linarith); omega,
   fun h ↦ by obtain ⟨h1, _, h3⟩ := hindep (s - r) (-s + r) (-r) (by push_cast; linarith); omega⟩

private lemma symbol_eq_of_u_eq_v_ne_ab {a b u v : ℝ} {c₁ c₂ : Fin 3} (hab : a < b)
    (hua : u ≠ a) (hub : u ≠ b) (huv : u = v)
    (hu : (c₁ = 0 → u ∈ Set.Icc 0 a) ∧ (c₁ = 1 → u ∈ Set.Icc a b) ∧
      (c₁ = 2 → u ∈ Set.Icc b 1))
    (hv : (c₂ = 0 → v ∈ Set.Icc 0 a) ∧ (c₂ = 1 → v ∈ Set.Icc a b) ∧
      (c₂ = 2 → v ∈ Set.Icc b 1)) : c₁ = c₂ := by
  have hc₁ : c₁.1 < 3 := c₁.2; have hc₂ : c₂.1 < 3 := c₂.2
  interval_cases h1 : c₁.1 <;> interval_cases h2 : c₂.1
  · exact Fin.ext (h1.trans h2.symm)
  · exact absurd (by linarith [(hu.1 (Fin.ext h1)).2, (hv.2.1 (Fin.ext h2)).1]) hua
  · exact absurd (by linarith [(hu.1 (Fin.ext h1)).2, (hv.2.2 (Fin.ext h2)).1]) hab.not_ge
  · exact absurd (by linarith [(hu.2.1 (Fin.ext h1)).1, (hv.1 (Fin.ext h2)).2]) hua
  · exact Fin.ext (h1.trans h2.symm)
  · exact absurd (by linarith [(hu.2.1 (Fin.ext h1)).2, (hv.2.2 (Fin.ext h2)).1]) hub
  · exact absurd (by linarith [(hu.2.2 (Fin.ext h1)).1, (hv.1 (Fin.ext h2)).2]) hab.not_ge
  · exact absurd (by linarith [(hu.2.2 (Fin.ext h1)).1, (hv.2.1 (Fin.ext h2)).2]) hub
  · exact Fin.ext (h1.trans h2.symm)

private lemma iet_sync_propagate {a b : ℝ} (hab : a < b) {p q : ℤ → Fin 3} {u₀ : ℝ}
    {m m' : ℤ → ℤ} {uSeq vSeq : ℤ → ℝ}
    (hu_Icc : ∀ k : ℤ, uSeq k ∈ Set.Icc (0 : ℝ) 1) (hv_Icc : ∀ k : ℤ, vSeq k ∈ Set.Icc (0 : ℝ) 1)
    (hu_eq : ∀ k : ℤ, uSeq k = u₀ + (ietStepSum p k : ℝ) * (1 - a) - (m k : ℝ) * (1 + b - a))
    (hv_eq : ∀ k : ℤ, vSeq k = u₀ + (ietStepSum q k : ℝ) * (1 - a) - (m' k : ℝ) * (1 + b - a))
    (hu_sym : ∀ k : ℤ, (p k = 0 → uSeq k ∈ Set.Icc 0 a) ∧
      (p k = 1 → uSeq k ∈ Set.Icc a b) ∧ (p k = 2 → uSeq k ∈ Set.Icc b 1))
    (hv_sym : ∀ k : ℤ, (q k = 0 → vSeq k ∈ Set.Icc 0 a) ∧
      (q k = 1 → vSeq k ∈ Set.Icc a b) ∧ (q k = 2 → vSeq k ∈ Set.Icc b 1))
    (h_av : ∀ s : ℤ, 2 ≤ s → ∀ r : ℤ,
      u₀ + (s : ℝ) * (1 - a) - (r : ℝ) * (1 + b - a) ≠ a ∧
      u₀ + (s : ℝ) * (1 - a) - (r : ℝ) * (1 + b - a) ≠ b)
    {k₀ k₁ : ℤ} (hsum₀ : ietStepSum p k₀ = ietStepSum q k₁) (hs_ge : 2 ≤ ietStepSum p k₀) :
    ∀ n : ℕ, ietStepSum p (k₀ + n) = ietStepSum q (k₁ + n) ∧ p (k₀ + n) = q (k₁ + n) := by
  intro n; induction n with
  | zero =>
    have huv := eq_of_mem_Icc_of_sub_eq_int_mul hab (hu_Icc k₀) (hv_Icc k₁)
      (m := m' k₁ - m k₀) (by rw [hu_eq k₀, hv_eq k₁, hsum₀]; push_cast; ring)
    have hav := h_av (ietStepSum p k₀) hs_ge (m k₀); rw [← hu_eq k₀] at hav
    exact ⟨by simpa using hsum₀, by
      simpa using symbol_eq_of_u_eq_v_ne_ab hab hav.1 hav.2 huv (hu_sym k₀) (hv_sym k₁)⟩
  | succ n ih =>
    obtain ⟨hsum_ih, hpq_ih⟩ := ih
    have hsum_step : ietStepSum p (k₀ + (n + 1 : ℕ)) = ietStepSum q (k₁ + (n + 1 : ℕ)) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← add_assoc, ietStepSum_add_one,
        ietStepSum_add_one, hsum_ih, hpq_ih]
    have hs_ge' : 2 ≤ ietStepSum p (k₀ + (n + 1 : ℕ)) := by
      have := ietStepSum_add_ge p k₀ (n + 1); omega
    have huv := eq_of_mem_Icc_of_sub_eq_int_mul hab (hu_Icc (k₀ + (n + 1 : ℕ)))
      (hv_Icc (k₁ + (n + 1 : ℕ))) (m := m' _ - m _)
      (by rw [hu_eq _, hv_eq _, hsum_step]; push_cast; ring)
    have hav := h_av (ietStepSum p (k₀ + (n + 1 : ℕ))) hs_ge' (m (k₀ + (n + 1 : ℕ)))
    rw [← hu_eq _] at hav
    exact ⟨hsum_step, symbol_eq_of_u_eq_v_ne_ab hab hav.1 hav.2 huv (hu_sym _) (hv_sym _)⟩

section AsymptoticHelpers

attribute [local instance] twoSidedShiftMetricSpace ietSubshiftMetricSpace

private lemma apply_zero_eq_of_dist_lt_one {x y : ℤ → Fin 3} (h : dist x y < 1) : x 0 = y 0 := by
  by_contra hne
  let φ : (ℤ → Fin 3) → (ℕ → Fin 3) := fun z m ↦ z (intNatEquiv.symm m)
  have h0 : φ x 0 ≠ φ y 0 := by simpa [φ, intNatEquiv_symm_zero] using hne
  have hfd : PiNat.firstDiff (φ x) (φ y) = 0 := by
    by_contra hpos; exact h0 (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
  have hd : dist x y = 1 := by
    change @dist (ℕ → Fin 3) (oneSidedShiftMetricSpace (Fin 3)).toDist (φ x) (φ y) = 1
    rw [PiNat.dist_eq_of_ne (fun hEq ↦ h0 (congrFun hEq 0)), hfd, pow_zero]
  linarith

private lemma eventually_eq_of_mem_stable_inter_unstable {a b : ℝ} {h0a : 0 < a} {hab : a < b}
    {hb1 : b < 1} {p q : ietSubshift a b h0a hab hb1}
    (hs : q ∈ stableSet (ietShift a b h0a hab hb1) p)
    (hu : q ∈ unstableSet (ietShift a b h0a hab hb1) p) :
    ∃ M : ℕ, ∀ k : ℤ, (M : ℤ) ≤ |k| → p.1 k = q.1 k := by
  rw [mem_stableSet_iff, Metric.tendsto_atTop] at hs
  rw [mem_unstableSet_iff, Metric.tendsto_atTop] at hu
  obtain ⟨N₁, hN₁⟩ := hs 1 zero_lt_one; obtain ⟨N₂, hN₂⟩ := hu 1 zero_lt_one
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  rcases le_or_gt 0 k with hk0 | hk0
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk0
    rw [abs_of_nonneg hk0, hn] at hk
    have hdist := hN₁ n ((le_max_left N₁ N₂).trans (Int.ofNat_le.mp hk))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ietSubshift_dist_eq,
      ietShift_zpow_apply, ietShift_zpow_apply, Subshift.coe_restrictShift,
      Subshift.coe_restrictShift] at hdist
    have h0 := apply_zero_eq_of_dist_lt_one hdist
    rw [shift_apply, shift_apply, add_zero, ← hn] at h0; exact h0
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
    rw [abs_of_neg hk0, hn] at hk
    have hdist := hN₂ n ((le_max_right N₁ N₂).trans (Int.ofNat_le.mp hk))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ietSubshift_dist_eq,
      ietShift_zpow_apply, ietShift_zpow_apply, Subshift.coe_restrictShift,
      Subshift.coe_restrictShift] at hdist
    have h0 := apply_zero_eq_of_dist_lt_one hdist
    rw [shift_apply, shift_apply, add_zero, show -(n : ℤ) = k by omega] at h0; exact h0

private lemma no_doublyAsymptotic_lt_at_zero {a b : ℝ} (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hindep : ∀ k₀ k₁ k₂ : ℤ, (k₀ : ℝ) + k₁ * a + k₂ * b = 0 → k₀ = 0 ∧ k₁ = 0 ∧ k₂ = 0)
    {p q : ietSubshift a b h0a hab hb1} (hneg : ∀ k < 0, p.1 k = q.1 k)
    (hlt0 : p.1 0 < q.1 0) {M : ℤ} (hM : 1 ≤ M) (hpos : ∀ k ≥ M, p.1 k = q.1 k) : False := by
  obtain ⟨u₀, u, m, hu₀, hu_Icc, hu_eq, hu_sym⟩ := exists_limit_orbit_of_mem_ietSubshift p
  obtain ⟨v₀, v, m', hv₀, hv_Icc, hv_eq, hv_sym⟩ := exists_limit_orbit_of_mem_ietSubshift q
  obtain ⟨huv₀, hsumM⟩ := agree_neg_and_pos_forces_sync h0a hab hb1 hindep hneg hpos
    hu₀ hv₀ hv_Icc hu_eq hv_eq hu_sym hv_sym
  have hu_at0 := eq_of_mem_Icc_of_sub_eq_int_mul hab (hu_Icc 0) hu₀ (m := -m 0)
    (by rw [hu_eq 0, ietStepSum_zero]; push_cast; ring)
  have hv_at0 := eq_of_mem_Icc_of_sub_eq_int_mul hab (hv_Icc 0) hv₀ (m := -m' 0)
    (by rw [hv_eq 0, ietStepSum_zero]; push_cast; ring)
  have hp0_ne : p.1 0 ≠ 2 := fun hp2 ↦ by
    have h1 : (p.1 0).1 < (q.1 0).1 := hlt0; have h2 := (q.1 0).2; rw [hp2] at h1; omega
  have hfinp : (p.1 0).1 < 3 := (p.1 0).2; have hfinq : (q.1 0).1 < 3 := (q.1 0).2
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ M - 1)
  interval_cases hpv : (p.1 0).1
  · have hp0 : p.1 0 = 0 := Fin.ext hpv
    have hq1 : q.1 0 = 1 := by
      interval_cases hqv : (q.1 0).1
      · exact absurd (Fin.ext (hpv.trans hqv.symm)) hlt0.ne
      · exact Fin.ext hqv
      · linarith [((hu_sym 0).1 hp0).2, ((hv_sym 0).2.2 (Fin.ext hqv)).1, hu_at0, hv_at0, huv₀]
    have hu0_eq_a : u₀ = a := by
      linarith [((hu_sym 0).1 hp0).2, ((hv_sym 0).2.1 hq1).1, hu_at0, hv_at0, huv₀]
    have hu1_eq : u 1 = 1 := by
      have hu1_raw : u 1 = 1 - (m 1 : ℝ) * (1 + b - a) := by
        rw [hu_eq 1, show (1 : ℤ) = 0 + 1 from rfl, ietStepSum_add_one, ietStepSum_zero, zero_add,
          hp0, ietWeight_zero, hu0_eq_a]; push_cast; ring
      have hm1_0 : m 1 = 0 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m 1 : ℝ) ≤ -1 := by exact_mod_cast (by omega : m 1 ≤ -1)
          nlinarith [(hu_Icc 1).2]
        · have : (1 : ℝ) ≤ (m 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ m 1)
          nlinarith [(hu_Icc 1).1]
      rwa [hm1_0, Int.cast_zero, zero_mul, sub_zero] at hu1_raw
    have hp1 : p.1 1 = 2 := by
      have hfin1 : (p.1 1).1 < 3 := (p.1 1).2
      interval_cases h1v : (p.1 1).1 <;>
        [linarith [((hu_sym 1).1 (Fin.ext h1v)).2, hu1_eq];
         linarith [((hu_sym 1).2.1 (Fin.ext h1v)).2, hu1_eq]; exact Fin.ext h1v]
    have hsum_p1 : ietStepSum p.1 1 = 1 := by
      rw [show (1 : ℤ) = 0 + 1 from rfl, ietStepSum_add_one, ietStepSum_zero, hp0]; simp
    have hsum_p2 : ietStepSum p.1 2 = 2 := by
      rw [show (2 : ℤ) = 1 + 1 from rfl, ietStepSum_add_one, hsum_p1, hp1]; simp
    have hsum_q1 : ietStepSum q.1 1 = 2 := by
      rw [show (1 : ℤ) = 0 + 1 from rfl, ietStepSum_add_one, ietStepSum_zero, hq1]; simp
    have hsync := (iet_sync_propagate hab (u₀ := a) hu_Icc hv_Icc
      (fun k ↦ by rw [hu_eq k, hu0_eq_a]) (fun k ↦ by rw [hv_eq k, ← huv₀, hu0_eq_a])
      hu_sym hv_sym (fun s hs r ↦ orbit_avoid_a_b_from_a hindep hs r) (k₀ := 2) (k₁ := 1)
      (by rw [hsum_p2, hsum_q1]) (by rw [hsum_p2]) n).1
    rw [show (2 : ℤ) + n = M + 1 by omega, show (1 : ℤ) + n = M by omega,
      ietStepSum_add_one, hsumM] at hsync
    have := one_le_ietWeight (p.1 M); omega
  · have hp1 : p.1 0 = 1 := Fin.ext hpv
    have hq2 : q.1 0 = 2 := Fin.ext (by omega : (q.1 0).1 = 2)
    have hv0_eq_b : v₀ = b := by
      linarith [((hu_sym 0).2.1 hp1).2, ((hv_sym 0).2.2 hq2).1, hu_at0, hv_at0, huv₀]
    have hv1_eq : v 1 = 0 := by
      have hv1_raw : v 1 = (1 - (m' 1 : ℝ)) * (1 + b - a) := by
        rw [hv_eq 1, show (1 : ℤ) = 0 + 1 from rfl, ietStepSum_add_one, ietStepSum_zero, zero_add,
          hq2, ietWeight_two, hv0_eq_b]; push_cast; ring
      have hm'1_1 : m' 1 = 1 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m' 1 : ℝ) ≤ 0 := by exact_mod_cast (by omega : m' 1 ≤ 0)
          nlinarith [(hv_Icc 1).2]
        · have : (2 : ℝ) ≤ (m' 1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ m' 1)
          nlinarith [(hv_Icc 1).1]
      rwa [hm'1_1, Int.cast_one, sub_self, zero_mul] at hv1_raw
    have hq1 : q.1 1 = 0 := by
      have hfin1 : (q.1 1).1 < 3 := (q.1 1).2
      interval_cases h1v : (q.1 1).1 <;>
        [exact Fin.ext h1v; linarith [((hv_sym 1).2.1 (Fin.ext h1v)).1, hv1_eq];
         linarith [((hv_sym 1).2.2 (Fin.ext h1v)).1, hv1_eq]]
    have hsum_p1 : ietStepSum p.1 1 = 2 := by
      rw [show (1 : ℤ) = 0 + 1 from rfl, ietStepSum_add_one, ietStepSum_zero, hp1]; simp
    have hsum_q1 : ietStepSum q.1 1 = 1 := by
      rw [show (1 : ℤ) = 0 + 1 from rfl, ietStepSum_add_one, ietStepSum_zero, hq2]; simp
    have hsum_q2 : ietStepSum q.1 2 = 2 := by
      rw [show (2 : ℤ) = 1 + 1 from rfl, ietStepSum_add_one, hsum_q1, hq1]; simp
    have hsync := (iet_sync_propagate hab (u₀ := b) hu_Icc hv_Icc
      (fun k ↦ by rw [hu_eq k, huv₀, hv0_eq_b]) (fun k ↦ by rw [hv_eq k, hv0_eq_b])
      hu_sym hv_sym (fun s hs r ↦ orbit_avoid_a_b_from_b hindep hs r) (k₀ := 1) (k₁ := 2)
      (by rw [hsum_p1, hsum_q2]) (by rw [hsum_p1]) n).1
    rw [show (1 : ℤ) + n = M by omega, show (2 : ℤ) + n = M + 1 by omega,
      ietStepSum_add_one, hsumM] at hsync
    have := one_le_ietWeight (q.1 M); omega
  · exact absurd (Fin.ext hpv) hp0_ne

/-- Under rational independence of `{1, a, b}` over `ℤ`, the IET subshift has no distinct
doubly-asymptotic pairs. -/
theorem no_doublyAsymptotic_ietSubshift {a b : ℝ} (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hindep : ∀ k₀ k₁ k₂ : ℤ, (k₀ : ℝ) + k₁ * a + k₂ * b = 0 → k₀ = 0 ∧ k₁ = 0 ∧ k₂ = 0)
    (p q : ietSubshift a b h0a hab hb1) (hpq : p ≠ q) :
    ¬ (q ∈ stableSet (ietShift a b h0a hab hb1) p ∧
      q ∈ unstableSet (ietShift a b h0a hab hb1) p) := by
  rintro ⟨hs, hu⟩
  obtain ⟨M₀, hM₀⟩ := eventually_eq_of_mem_stable_inter_unstable hs hu
  have hne_idx : ∃ j : ℤ, p.1 j ≠ q.1 j := by by_contra! hall; exact hpq (Subtype.ext (funext hall))
  have hex_shift : ∃ j₀ : ℤ, p.1 j₀ ≠ q.1 j₀ ∧ ∀ j < j₀, p.1 j = q.1 j := by
    obtain ⟨j, hj⟩ := hne_idx
    have hj_abs : j.natAbs < M₀ := by
      by_contra hge
      exact hj (hM₀ j (by rw [← Int.natCast_natAbs]; exact_mod_cast not_lt.mp hge))
    have hneg_base : p.1 (-(M₀ : ℤ)) = q.1 (-(M₀ : ℤ)) :=
      hM₀ (-(M₀ : ℤ)) (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)])
    obtain ⟨t₀, ht₀_ne, ht₀_min⟩ := exists_nat_first_ne p.1 q.1 (-(M₀ : ℤ)) hneg_base
      (j + (M₀ : ℤ)).toNat (by
        have hnonneg : 0 ≤ j + (M₀ : ℤ) := by
          have := Int.natCast_natAbs j; have := abs_le.mp (show |j| ≤ (M₀ : ℤ) by omega); omega
        rwa [Int.toNat_of_nonneg hnonneg, add_comm, add_neg_cancel_right])
    refine ⟨-(M₀ : ℤ) + ((t₀ + 1 : ℕ) : ℤ), ht₀_ne, fun j' hj' ↦ ?_⟩
    by_cases hlt : j' < -(M₀ : ℤ)
    · exact hM₀ j' (by rw [abs_of_neg (by omega)]; omega)
    · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j' - (-(M₀ : ℤ)))
      rw [show j' = -(M₀ : ℤ) + (s : ℤ) by omega]; exact ht₀_min s (by omega)
  obtain ⟨j₀, hj₀_ne, hj₀_min⟩ := hex_shift
  let T := ietShift a b h0a hab hb1
  let p' : ietSubshift a b h0a hab hb1 := (T ^ j₀) p
  let q' : ietSubshift a b h0a hab hb1 := (T ^ j₀) q
  have hpq' : p'.1 0 ≠ q'.1 0 := by
    simpa [p', q', T, ietShift_zpow_apply, Subshift.coe_restrictShift] using hj₀_ne
  have hneg' : ∀ k < 0, p'.1 k = q'.1 k := fun k hk ↦ by
    simpa [p', q', T, ietShift_zpow_apply, Subshift.coe_restrictShift] using
      hj₀_min (j₀ + k) (by omega)
  have hpos' : ∀ k ≥ (M₀ : ℤ) + j₀.natAbs + 1, p'.1 k = q'.1 k := fun k hk ↦ by
    simpa [p', q', T, ietShift_zpow_apply, Subshift.coe_restrictShift] using
      hM₀ (j₀ + k) (by
        have := Int.natCast_natAbs j₀; rw [le_abs]; left; linarith [neg_abs_le j₀])
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq') with hlt | hgt
  · exact no_doublyAsymptotic_lt_at_zero h0a hab hb1 hindep hneg' hlt (by omega) hpos'
  · exact no_doublyAsymptotic_lt_at_zero h0a hab hb1 hindep (fun k hk ↦ (hneg' k hk).symm)
      hgt (by omega) (fun k hk ↦ (hpos' k hk).symm)

end AsymptoticHelpers

end NoDoublyAsymptotic

end

end Papers.arxiv_2412_10201
