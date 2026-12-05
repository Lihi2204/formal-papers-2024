module

/- Source paper attribution (adapted work):
   Adapted and modified as an AI-generated Lean 4 formalization from:
   Bruce Fang, Pamela E. Harris, Brian M. Kamau, and David Wang,
   "Vacillating parking functions", arXiv:2402.02538 (v1),
   https://arxiv.org/abs/2402.02538v1.
   Copyright © 2024 Bruce Fang, Pamela E. Harris, Brian M. Kamau, David Wang.
   Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties; see Section 5 (Disclaimer of Warranties and
   Limitation of Liability) of CC BY 4.0. No endorsement by the original authors
   or licensor is implied. -/

public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Papers.arxiv_2402_02538.Basic

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence

/-!
# Non-Decreasing Vacillating Parking Functions and Continued Fractions of `\sqrt{2}`

This module enumerates the set `\mathrm{VPF}_n^\uparrow` (`nonDecreasingVacillating n`) of
non-decreasing vacillating parking functions of length `n` and establishes its connection to the
continued fraction expansion of `\sqrt{2}`.

First, we show that every tuple `x ∈ \mathrm{VPF}_n^\uparrow` satisfies the entrywise displacement
bound `|x_i - i| ≤ 1` (`i - 1 ≤ a_i ≤ i + 1` in `1`-indexed notation). Partitioning
`\mathrm{VPF}_n^\uparrow` for `n ≥ 2` according to whether `0`, `1`, or `2` entries equal the last
spot `n` yields the Pell-Lucas / companion Pell recurrence
`|\mathrm{VPF}_n^\uparrow| = 2 |\mathrm{VPF}_{n - 1}^\uparrow| + |\mathrm{VPF}_{n - 2}^\uparrow|`.
Finally, we compute the continued fraction expansion `\sqrt{2} = [1; 2, 2, 2, \dots]` together with
the numerator and denominator recurrences of its convergents (`Real.convergent` and
`GenContFract.of`), deduce that `|\mathrm{VPF}_n^\uparrow|` equals the numerator of the `n`-th
convergent of `\sqrt{2}` for `n ≥ 1`, and establish the closed formula
`|\mathrm{VPF}_n^\uparrow| = ((1 + \sqrt{2})^n + (1 - \sqrt{2})^n) / 2`.

## Main declarations

* `Papers.arxiv_2402_02538.mem_nonDecreasingVacillating_bounds`,
  `Papers.arxiv_2402_02538.mem_nonDecreasingVacillating_oneIndexed_bounds`:
  entrywise bounds `i.1 ≤ (x i).1 + 1 ∧ (x i).1 ≤ i.1 + 1` on `x ∈ nonDecreasingVacillating n`.
* `Papers.arxiv_2402_02538.card_nonDecreasingVacillating_recurrence`,
  `Papers.arxiv_2402_02538.card_nonDecreasingVacillating_three`,
  `Papers.arxiv_2402_02538.card_nonDecreasingVacillating_four`:
  two-step recurrence `(nonDecreasingVacillating n).card = 2 * ... + ...` for `2 ≤ n` and explicit
  values for `n = 3, 4`.
* `Papers.arxiv_2402_02538.num_convergent_sqrt_two_zero`,
  `Papers.arxiv_2402_02538.den_convergent_sqrt_two_zero`,
  `Papers.arxiv_2402_02538.num_convergent_sqrt_two_one`,
  `Papers.arxiv_2402_02538.den_convergent_sqrt_two_one`,
  `Papers.arxiv_2402_02538.num_convergent_sqrt_two_add_two`,
  `Papers.arxiv_2402_02538.den_convergent_sqrt_two_add_two`:
  initial values and two-step recurrences for the numerators and denominators of
  `(Real.sqrt 2).convergent`.
* `Papers.arxiv_2402_02538.of_sqrt_two_h`, `Papers.arxiv_2402_02538.partDens_of_sqrt_two_get`,
  `Papers.arxiv_2402_02538.nums_of_sqrt_two_eq_num_convergent`,
  `Papers.arxiv_2402_02538.dens_of_sqrt_two_eq_den_convergent`:
  continued fraction expansion `\sqrt{2} = [1; 2, 2, 2, \dots]` via `GenContFract.of (Real.sqrt 2)`
  and agreement of its continuants with `(Real.sqrt 2).convergent`.
* `Papers.arxiv_2402_02538.card_nonDecreasingVacillating_eq_num_convergent_sqrt_two`,
  `Papers.arxiv_2402_02538.card_nonDecreasingVacillating_eq_nums_of_sqrt_two`,
  `Papers.arxiv_2402_02538.convs_of_sqrt_two_eq_card_nonDecreasingVacillating_div_den`:
  combinatorial interpretation of the `n`-th convergent numerator of `\sqrt{2}` as
  `|\mathrm{VPF}_n^\uparrow|` for `1 ≤ n`.
* `Papers.arxiv_2402_02538.card_nonDecreasingVacillating_eq_sqrt_two_closed_of_one_le`,
  `Papers.arxiv_2402_02538.card_nonDecreasingVacillating_eq_sqrt_two_closed`:
  closed-form formula `((1 + \sqrt{2})^n + (1 - \sqrt{2})^n) / 2` for `|\mathrm{VPF}_n^\uparrow|`.

## Source correspondence

* `arXiv:2402.02538v1`, Section 3.1 (`\label{mmp1}`): Lemma `\label{structure1}`, Theorem
  `\label{cardinality}`, Subsection `\label{continued fractions}`, equation
  `\label{eq:convergents root 2}`, the unlabelled continued-fraction corollary on lines 423–425,
  and Corollary `\label{sqrt2}`.
-/

public section

namespace Papers.arxiv_2402_02538

/-! ### Entrywise displacement bounds on `\mathrm{VPF}_n^\uparrow` -/

/-- Every non-decreasing vacillating parking function `x ∈ \mathrm{VPF}_n^\uparrow` satisfies
`i.1 ≤ (x i).1 + 1` and `(x i).1 ≤ i.1 + 1` at each index `i : Fin n`. -/
theorem mem_nonDecreasingVacillating_bounds {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ nonDecreasingVacillating n) (i : Fin n) :
    i.1 ≤ (x i).1 + 1 ∧ (x i).1 ≤ i.1 + 1 := by
  rcases mem_nonDecreasingVacillating.mp hx with ⟨hvpf, hmono⟩
  rcases isVacillatingParkingFunction_iff.mp hvpf with ⟨f, hf⟩
  have hbij := bijective_of_vacillatingOutcome_eq_some hf
  have hb : ∀ c : Fin n, (x c).1 ≤ (f c).1 + 1 ∧ (f c).1 ≤ (x c).1 + 1 := fun c ↦
    bounds_of_mem_vacillatingCandidates_one
      (apply_mem_vacillatingCandidates_of_vacillatingOutcome hf c)
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hsub : (Finset.Iic i).image f ⊆ Finset.Iio i := fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨c, hc, rfl⟩
      have hxc : (x c).1 ≤ (x i).1 := hmono (Finset.mem_Iic.mp hc)
      have hfc := (hb c).2; exact Finset.mem_Iio.mpr (Fin.lt_def.mpr (by omega))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hbij.1, Fin.card_Iic, Fin.card_Iio] at hcard; omega
  · by_contra! hgt
    have hsub : (Finset.Ici i).image f ⊆ Finset.Ioi i := fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨c, hc, rfl⟩
      have hxc : (x i).1 ≤ (x c).1 := hmono (Finset.mem_Ici.mp hc)
      have hfc := (hb c).1; exact Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by omega))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hbij.1, Fin.card_Ici, Fin.card_Ioi] at hcard
    have hi := i.2; omega

/-- `1`-indexed formulation of `Papers.arxiv_2402_02538.mem_nonDecreasingVacillating_bounds`: for
`x ∈ \mathrm{VPF}_n^\uparrow`, car `i.1 + 1` has `1`-indexed preference `(x i).1 + 1` satisfying
`(i.1 + 1) - 1 ≤ (x i).1 + 1 ≤ (i.1 + 1) + 1`. -/
theorem mem_nonDecreasingVacillating_oneIndexed_bounds {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ nonDecreasingVacillating n) (i : Fin n) :
    (i.1 + 1) - 1 ≤ (x i).1 + 1 ∧ (x i).1 + 1 ≤ (i.1 + 1) + 1 := by
  have h := mem_nonDecreasingVacillating_bounds hx i; omega

/-! ### Boundary bijections and two-step recurrence for `|\mathrm{VPF}_n^\uparrow|` -/

private lemma ofFn_snoc {α : Type*} {k : ℕ} (y : Fin k → α) (a : α) :
    List.ofFn (Fin.snoc y a) = List.ofFn y ++ [a] := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  have hi1 : i < k + 1 := by simpa using h₁
  simp only [List.getElem_ofFn]
  by_cases hi : i < k
  · have hcast : (⟨i, hi1⟩ : Fin (k + 1)) = (⟨i, hi⟩ : Fin k).castSucc := rfl
    rw [hcast, Fin.snoc_castSucc, List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
  · have heq : i = k := by omega
    subst i; have hlast : (⟨k, hi1⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [hlast, Fin.snoc_last, List.getElem_append_right (by simp)]; simp

private lemma ofFn_comp_eq_map {α β : Type*} {k : ℕ} (g : α → β) (y : Fin k → α) :
    List.ofFn (g ∘ y) = (List.ofFn y).map g :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma filter_castSucc_empty (k : ℕ) :
    (Finset.univ.filter fun u : Fin k ↦ u.castSucc ∈ (∅ : Finset (Fin (k + 1)))) = ∅ := by
  ext; simp

private lemma subset_insert_of_step_eq_last {m : ℕ} {occ' : Finset (Fin (m + 2))}
    {p : Fin (m + 1)} (hstep : vacillatingStep 1 occ' p.castSucc = some (Fin.last (m + 1))) :
    ∀ s ∈ vacillatingCandidates 1 ((Fin.last m).castSucc),
      s ∈ insert (Fin.last (m + 1)) occ' := by
  have hb := bounds_of_mem_vacillatingCandidates_one (vacillatingStep_mem_candidates hstep)
  have hp : p = Fin.last m := by
    ext; have := p.2; simp only [Fin.val_castSucc, Fin.val_last] at hb ⊢; omega
  subst hp
  intro s hs
  rcases eq_or_ne s (Fin.last (m + 1)) with rfl | hne
  · exact Finset.mem_insert_self _ _
  refine Finset.mem_insert_of_mem ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hcands :
        vacillatingCandidates 1 ((Fin.last 0).castSucc) = [(Fin.last 0).castSucc, Fin.last 1] :=
      vacillatingCandidates_of_lt_of_lt (by simp) (by simp)
    have hs0 : s = (Fin.last 0).castSucc := by
      rcases List.mem_cons.mp (hcands ▸ hs) with rfl | hs'
      exacts [rfl, False.elim (hne (List.mem_singleton.mp hs'))]
    subst hs0; by_contra hs_not
    rw [vacillatingStep_def, hcands, List.find?_cons_of_pos (by simpa using hs_not)] at hstep
    simp at hstep
  · have hcands : vacillatingCandidates 1 ((Fin.last m).castSucc) =
        [(Fin.last m).castSucc, ⟨m - 1, by omega⟩, Fin.last (m + 1)] :=
      (vacillatingCandidates_of_le_of_lt (p := (Fin.last m).castSucc)
        (by simp; omega) (by simp)).trans (by simp [Fin.ext_iff])
    rw [vacillatingStep_def, hcands] at hstep
    have h0 : (Fin.last m).castSucc ∈ occ' := by
      by_contra h0
      rw [List.find?_cons_of_pos (by simpa using h0)] at hstep; simp [Fin.ext_iff] at hstep
    have h1 : (⟨m - 1, by omega⟩ : Fin (m + 2)) ∈ occ' := by
      by_contra h1
      rw [List.find?_cons_of_neg (by simpa using h0),
        List.find?_cons_of_pos (by simpa using h1)] at hstep
      simp only [Option.some.injEq, Fin.ext_iff, Fin.val_last] at hstep; omega
    rw [hcands] at hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl
    exacts [h0, h1, absurd rfl hne]

private lemma all_penult_cands_mem_of_last_mem_run {m : ℕ} {occ' : Finset (Fin (m + 2))}
    {ps : List (Fin (m + 1))} {ss₁ : List (Fin (m + 2))}
    (hrun : vacillatingRun 1 occ' (ps.map Fin.castSucc) = some ss₁)
    (hmem : Fin.last (m + 1) ∈ ss₁) :
    ∀ s ∈ vacillatingCandidates 1 ((Fin.last m).castSucc), s ∈ occ' ∪ ss₁.toFinset := by
  induction ps generalizing occ' ss₁ with
  | nil =>
    simp only [List.map_nil, vacillatingRun_nil, Option.some.injEq] at hrun
    subst hrun; cases hmem
  | cons p ps ih =>
    rcases vacillatingRun_cons_eq_some_iff.mp (by simpa using hrun) with
      ⟨s', ss₁', hstep, htail, rfl⟩
    have hunion : insert s' occ' ∪ ss₁'.toFinset = occ' ∪ (s' :: ss₁').toFinset := by ext; simp
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · intro s hs; rw [← hunion]
      exact Finset.mem_union_left _ (subset_insert_of_step_eq_last hstep s hs)
    · intro s hs; rw [← hunion]; exact ih htail hmem' s hs

private lemma monotone_snoc_iff {α : Type*} [Preorder α] {k : ℕ} (y : Fin k → α) (a : α) :
    Monotone (Fin.snoc y a) ↔ Monotone y ∧ ∀ u : Fin k, y u ≤ a := by
  refine ⟨fun hm ↦ ⟨fun u v huv ↦ ?_, fun u ↦ ?_⟩, fun ⟨hm, ha⟩ i j ↦ ?_⟩
  · simpa using hm (Fin.castSucc_le_castSucc_iff.mpr huv)
  · simpa using hm (Fin.le_last u.castSucc)
  · refine i.lastCases ?_ fun i' ↦ j.lastCases ?_ fun j' ↦ ?_
    · intro hij
      have hj : j = Fin.last k := le_antisymm (Fin.le_last j) hij
      subst hj; simp
    · intro _; simpa using ha i'
    · intro hij; simpa using hm (Fin.castSucc_le_castSucc_iff.mp hij)

private lemma snoc_castSucc_mem_nonDecreasingVacillating_iff {m : ℕ}
    {y : Fin (m + 1) → Fin (m + 1)} {a : Fin (m + 2)} (ha : (Fin.last m).castSucc ≤ a) :
    Fin.snoc (Fin.castSucc ∘ y) a ∈ nonDecreasingVacillating (m + 2) ↔
      y ∈ nonDecreasingVacillating (m + 1) := by
  simp only [mem_nonDecreasingVacillating, isVacillatingParkingFunction_iff_exists_vacillatingRun,
    monotone_snoc_iff]
  have hlist : List.ofFn (Fin.snoc (Fin.castSucc ∘ y) a) =
      (List.ofFn y).map Fin.castSucc ++ [a] := by rw [ofFn_snoc, ofFn_comp_eq_map]
  refine ⟨fun ⟨⟨ss, hrun⟩, hm, _⟩ ↦ ⟨?_, fun u v huv ↦ Fin.castSucc_le_castSucc_iff.mp (hm huv)⟩,
    fun ⟨⟨ss₀, hrun₀⟩, hm⟩ ↦ ⟨?_, fun u v huv ↦ Fin.castSucc_le_castSucc_iff.mpr (hm huv),
      fun u ↦ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last (y u))).trans ha⟩⟩
  · rw [hlist, vacillatingRun_append_eq_some_iff] at hrun
    rcases hrun with ⟨ss₁, ss₂, hrun₁, hrun₂, _⟩
    have hnot : Fin.last (m + 1) ∉ ss₁ := fun hmem ↦ by
      have hall := all_penult_cands_mem_of_last_mem_run hrun₁ hmem
      rcases vacillatingRun_cons_eq_some_iff.mp hrun₂ with ⟨s₂, _, hstep₂, _, _⟩
      have hs₂ := vacillatingStep_mem_candidates hstep₂
      have hs₂_pen : s₂ ∈ vacillatingCandidates 1 ((Fin.last m).castSucc) := by
        rw [mem_vacillatingCandidates] at hs₂ ⊢
        have ha_lt := a.2; have hs₂_lt := s₂.2; have ha_ge : m ≤ a.1 := ha
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at hs₂ ⊢; omega
      exact vacillatingStep_notMem_occ hstep₂ (by simpa using hall s₂ hs₂_pen)
    rcases vacillatingRun_of_notMem_last (filter_castSucc_empty (m + 1)) hrun₁ hnot with
      ⟨ss₀, _, hrun₀⟩
    exact ⟨ss₀, hrun₀⟩
  · have hrun₁ := vacillatingRun_castSucc_of_eq_some (filter_castSucc_empty (m + 1)) hrun₀
    have hlast_cand : Fin.last (m + 1) ∈ vacillatingCandidates 1 a := by
      rw [mem_vacillatingCandidates]
      have ha_lt := a.2; have ha_ge : m ≤ a.1 := ha
      simp only [Fin.ext_iff, Fin.val_last]; omega
    have hlast_notMem : Fin.last (m + 1) ∉ (ss₀.map Fin.castSucc).toFinset := by
      simp only [List.mem_toFinset, List.mem_map, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      rintro ⟨u, _, hu⟩; exact u.2.ne hu
    have hstep_ne : vacillatingStep 1 (ss₀.map Fin.castSucc).toFinset a ≠ none := fun hnone ↦
      hlast_notMem (vacillatingStep_eq_none_iff.mp hnone _ hlast_cand)
    obtain ⟨s₂, hs₂⟩ := Option.ne_none_iff_exists'.mp hstep_ne
    refine ⟨ss₀.map Fin.castSucc ++ [s₂], ?_⟩
    rw [hlist, vacillatingRun_append_eq_some_iff]
    exact ⟨ss₀.map Fin.castSucc, [s₂], hrun₁, by simp [vacillatingRun_cons, hs₂], rfl⟩

private lemma snoc_castSucc_injective {m : ℕ} (a : Fin (m + 2)) :
    Function.Injective (fun y : Fin (m + 1) → Fin (m + 1) ↦
      (Fin.snoc (Fin.castSucc ∘ y) a : Fin (m + 2) → Fin (m + 2))) := by
  intro y₁ y₂ h; funext u; simpa [Fin.ext_iff] using congrFun h u.castSucc

private lemma exists_snoc_castSucc {m : ℕ} {x : Fin (m + 2) → Fin (m + 2)}
    (hlt : ∀ u : Fin (m + 1), (x u.castSucc).1 < m + 1) :
    ∃ y : Fin (m + 1) → Fin (m + 1),
      Fin.snoc (Fin.castSucc ∘ y) (x (Fin.last (m + 1))) = x := by
  refine ⟨fun u ↦ ⟨(x u.castSucc).1, hlt u⟩, funext fun c ↦ c.lastCases (by simp) fun u ↦ ?_⟩
  ext; simp

private def liftTwo {m : ℕ} (z : Fin m → Fin m) : Fin (m + 2) → Fin (m + 2) :=
  Fin.snoc (Fin.snoc (fun u ↦ (z u).castSucc.castSucc) (Fin.last (m + 1))) (Fin.last (m + 1))

private lemma liftTwo_injective (m : ℕ) : Function.Injective (@liftTwo m) := by
  intro z₁ z₂ h; funext u; simpa [liftTwo] using congrFun h u.castSucc.castSucc

private lemma cands_last_eq (m : ℕ) :
    vacillatingCandidates 1 (Fin.last (m + 1)) = [Fin.last (m + 1), (Fin.last m).castSucc] :=
  (vacillatingCandidates_of_le_of_ge (p := Fin.last (m + 1))
    (by simp) (by simp)).trans (by simp [Fin.ext_iff])

private lemma notMem_last_and_penult_of_run_two_last {m : ℕ} {occ : Finset (Fin (m + 2))}
    {ss₂ : List (Fin (m + 2))}
    (hrun : vacillatingRun 1 occ [Fin.last (m + 1), Fin.last (m + 1)] = some ss₂) :
    Fin.last (m + 1) ∉ occ ∧ (Fin.last m).castSucc ∉ occ := by
  rcases vacillatingRun_cons_eq_some_iff.mp hrun with ⟨s₁, ss₂', hstep₁, hrun', _⟩
  rcases vacillatingRun_cons_eq_some_iff.mp hrun' with ⟨s₂, _, hstep₂, _, _⟩
  have hs₁_mem := vacillatingStep_mem_candidates hstep₁
  have hs₁_not := vacillatingStep_notMem_occ hstep₁
  have hs₂_mem := vacillatingStep_mem_candidates hstep₂
  have hs₂_not := vacillatingStep_notMem_occ hstep₂
  rw [cands_last_eq] at hs₁_mem hs₂_mem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs₁_mem hs₂_mem
  simp only [Finset.mem_insert, not_or] at hs₂_not
  refine ⟨fun hlast ↦ ?_, fun hpen ↦ ?_⟩
  · rcases hs₁_mem with rfl | rfl
    · exact hs₁_not hlast
    · rcases hs₂_mem with rfl | rfl
      exacts [hs₂_not.2 hlast, hs₂_not.1 rfl]
  · rcases hs₁_mem with rfl | rfl
    · rcases hs₂_mem with rfl | rfl
      exacts [hs₂_not.1 rfl, hs₂_not.2 hpen]
    · exact hs₁_not hpen

private lemma liftTwo_mem_nonDecreasingVacillating {m : ℕ} {z : Fin m → Fin m}
    (hz : z ∈ nonDecreasingVacillating m) :
    liftTwo z ∈ nonDecreasingVacillating (m + 2) := by
  rcases mem_nonDecreasingVacillating.mp hz with ⟨hvpf, hmono⟩
  rcases isVacillatingParkingFunction_iff_exists_vacillatingRun.mp hvpf with ⟨ss₀, hrun₀⟩
  rw [mem_nonDecreasingVacillating]
  refine ⟨isVacillatingParkingFunction_iff_exists_vacillatingRun.mpr ?_, ?_⟩
  · have hrun₁ := vacillatingRun_castSucc_of_eq_some (filter_castSucc_empty m) hrun₀
    have hrun₂ := vacillatingRun_castSucc_of_eq_some (filter_castSucc_empty (m + 1)) hrun₁
    let emb : Fin m → Fin (m + 2) := Fin.castSucc ∘ Fin.castSucc
    have hrun₂' : vacillatingRun 1 ∅ ((List.ofFn z).map emb) = some (ss₀.map emb) := by
      simpa only [List.map_map, emb] using hrun₂
    have hlist : List.ofFn (liftTwo z) =
        (List.ofFn z).map emb ++ [Fin.last (m + 1), Fin.last (m + 1)] := by
      rw [liftTwo, ofFn_snoc, ofFn_snoc, List.append_assoc, List.singleton_append]
      exact congrArg (· ++ _) (ofFn_comp_eq_map emb z)
    have hnot_ge : ∀ s : Fin (m + 2), m ≤ s.1 → s ∉ (ss₀.map emb).toFinset := by
      intro s hs
      simp only [List.mem_toFinset, List.mem_map, emb, Function.comp_apply, Fin.ext_iff,
        Fin.val_castSucc]
      rintro ⟨u, _, hu⟩; have := u.2; omega
    have hstep₁ :
        vacillatingStep 1 (ss₀.map emb).toFinset (Fin.last (m + 1)) = some (Fin.last (m + 1)) :=
      vacillatingStep_of_notMem 1 (hnot_ge _ (by simp))
    have hstep₂ : vacillatingStep 1 (insert (Fin.last (m + 1)) (ss₀.map emb).toFinset)
        (Fin.last (m + 1)) = some ((Fin.last m).castSucc) := by
      have hsub_not : (⟨(Fin.last (m + 1)).1 - 1, by omega⟩ : Fin (m + 2)) ∉
          insert (Fin.last (m + 1)) (ss₀.map emb).toFinset := by
        have heq : (⟨(Fin.last (m + 1)).1 - 1, by omega⟩ : Fin (m + 2)) =
            (Fin.last m).castSucc := by ext; simp
        rw [heq, Finset.mem_insert, not_or]; exact ⟨by simp [Fin.ext_iff], hnot_ge _ (by simp)⟩
      exact (vacillatingStep_of_mem_of_sub_notMem 1 (Finset.mem_insert_self _ _) (by simp)
        hsub_not).trans (congrArg some (by ext; simp))
    refine ⟨ss₀.map emb ++ [Fin.last (m + 1), (Fin.last m).castSucc], ?_⟩
    rw [hlist, vacillatingRun_append_eq_some_iff]
    exact ⟨ss₀.map emb, [Fin.last (m + 1), (Fin.last m).castSucc], hrun₂',
      by simp [vacillatingRun_cons, hstep₁, hstep₂], rfl⟩
  · rw [liftTwo, monotone_snoc_iff, monotone_snoc_iff]
    refine ⟨⟨fun u v huv ↦ ?_, fun _ ↦ Fin.le_last _⟩, fun _ ↦ Fin.le_last _⟩
    exact Fin.castSucc_le_castSucc_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr (hmono huv))

private lemma exists_liftTwo_of_penult_eq_last {m : ℕ} {x : Fin (m + 2) → Fin (m + 2)}
    (hx : x ∈ nonDecreasingVacillating (m + 2))
    (hpen : x ((Fin.last m).castSucc) = Fin.last (m + 1)) :
    ∃ z ∈ nonDecreasingVacillating m, liftTwo z = x := by
  rcases mem_nonDecreasingVacillating.mp hx with ⟨hvpf, hmono⟩
  have hlast : x (Fin.last (m + 1)) = Fin.last (m + 1) := by
    have hle := hmono (Fin.le_last ((Fin.last m).castSucc)); rw [hpen] at hle
    exact le_antisymm (Fin.le_last _) hle
  have hx_eq : x = Fin.snoc (Fin.snoc (fun u : Fin m ↦ x u.castSucc.castSucc)
      (Fin.last (m + 1))) (Fin.last (m + 1)) :=
    funext fun c ↦ c.lastCases (by simp [hlast]) fun c' ↦
      c'.lastCases (by simp [hpen]) fun _ ↦ by simp
  rcases isVacillatingParkingFunction_iff_exists_vacillatingRun.mp hvpf with ⟨ss, hrun⟩
  have hlist : List.ofFn x = List.ofFn (fun u : Fin m ↦ x u.castSucc.castSucc) ++
      [Fin.last (m + 1), Fin.last (m + 1)] := by
    conv_lhs => rw [hx_eq]
    rw [ofFn_snoc, ofFn_snoc, List.append_assoc, List.singleton_append]
  rw [hlist, vacillatingRun_append_eq_some_iff] at hrun
  rcases hrun with ⟨ss₁, ss₂, hrun₁, hrun₂, _⟩
  rw [Finset.empty_union] at hrun₂
  obtain ⟨hlast_not, hpen_not⟩ := notMem_last_and_penult_of_run_two_last hrun₂
  have hlt_m : ∀ u : Fin m, (x u.castSucc.castSucc).1 < m := fun u ↦ by
    have hbu := (mem_nonDecreasingVacillating_bounds hx u.castSucc.castSucc).2
    simp only [Fin.val_castSucc] at hbu; have hu_lt := u.2
    have hne_m : (x u.castSucc.castSucc).1 ≠ m := fun heq ↦ by
      have hx_pen : x u.castSucc.castSucc = (Fin.last m).castSucc := by ext; simpa using heq
      have hsplit : List.ofFn (fun v : Fin m ↦ x v.castSucc.castSucc) =
          (List.ofFn fun v : Fin m ↦ x v.castSucc.castSucc).take u.1 ++
            (Fin.last m).castSucc ::
              (List.ofFn fun v : Fin m ↦ x v.castSucc.castSucc).drop (u.1 + 1) := by
        conv_lhs =>
          rw [← List.take_append_drop u.1 (List.ofFn fun v : Fin m ↦ x v.castSucc.castSucc)]
        rw [List.drop_eq_getElem_cons (by simp)]; simp [hx_pen]
      rw [hsplit, vacillatingRun_append_eq_some_iff] at hrun₁
      rcases hrun₁ with ⟨ssa, ssb, _, hrunb, rfl⟩
      rcases vacillatingRun_cons_eq_some_iff.mp hrunb with ⟨su, _, hstepu, _, rfl⟩
      have hpen_not_ssa : (Fin.last m).castSucc ∉ ∅ ∪ ssa.toFinset := fun hm ↦
        hpen_not (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp
          (by simpa using hm))))
      rw [vacillatingStep_of_notMem 1 hpen_not_ssa] at hstepu
      obtain ⟨rfl⟩ := Option.some.inj hstepu
      exact hpen_not (List.mem_toFinset.mpr (by simp))
    omega
  let z : Fin m → Fin m := fun u ↦ ⟨(x u.castSucc.castSucc).1, hlt_m u⟩
  have hfun : (fun u : Fin m ↦ (z u).castSucc.castSucc) = fun u ↦ x u.castSucc.castSucc := by
    funext u; ext; simp [z]
  have hlift : liftTwo z = x := by rw [hx_eq, liftTwo, hfun]
  have hz_list : List.ofFn (fun u : Fin m ↦ x u.castSucc.castSucc) =
      ((List.ofFn z).map Fin.castSucc).map Fin.castSucc := by
    rw [List.map_map, ← ofFn_comp_eq_map]; exact congrArg List.ofFn hfun.symm
  rw [hz_list] at hrun₁
  rcases vacillatingRun_of_notMem_last (filter_castSucc_empty (m + 1)) hrun₁
    (fun hm ↦ hlast_not (List.mem_toFinset.mpr hm)) with ⟨ss₁', rfl, hrun₁'⟩
  have hlast_m_not : Fin.last m ∉ ss₁' := fun hm ↦
    hpen_not (List.mem_toFinset.mpr (List.mem_map_of_mem hm))
  rcases vacillatingRun_of_notMem_last (filter_castSucc_empty m) hrun₁' hlast_m_not with
    ⟨ss₀, _, hrun₀⟩
  refine ⟨z, mem_nonDecreasingVacillating.mpr
    ⟨isVacillatingParkingFunction_iff_exists_vacillatingRun.mpr ⟨ss₀, hrun₀⟩, fun u v huv ↦ ?_⟩,
    hlift⟩
  exact Fin.le_iff_val_le_val.mpr
    (hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr huv)))

/-- Two-step recurrence for the number of non-decreasing vacillating parking functions: for every
`n ≥ 2`, `|\mathrm{VPF}_n^\uparrow| = 2 |\mathrm{VPF}_{n - 1}^\uparrow| +
|\mathrm{VPF}_{n - 2}^\uparrow|`. -/
theorem card_nonDecreasingVacillating_recurrence {n : ℕ} (hn : 2 ≤ n) :
    (nonDecreasingVacillating n).card =
      2 * (nonDecreasingVacillating (n - 1)).card + (nonDecreasingVacillating (n - 2)).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub2 : m + 2 - 2 = m := by omega
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub, hsub2]
  let S := nonDecreasingVacillating (m + 2)
  let S₀ := S.filter fun x ↦ x (Fin.last (m + 1)) = (Fin.last m).castSucc
  let S₁ := S.filter fun x ↦
    x (Fin.last (m + 1)) = Fin.last (m + 1) ∧ x ((Fin.last m).castSucc) ≠ Fin.last (m + 1)
  let S₂ := S.filter fun x ↦ x ((Fin.last m).castSucc) = Fin.last (m + 1)
  have hunion : S = S₀ ∪ (S₁ ∪ S₂) := by
    ext x; simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
    have hb := (mem_nonDecreasingVacillating_bounds hx (Fin.last (m + 1))).1
    have hlt := (x (Fin.last (m + 1))).2; simp only [Fin.val_last] at hb
    rcases (by omega : (x (Fin.last (m + 1))).1 = m ∨ (x (Fin.last (m + 1))).1 = m + 1) with hm | h1
    · exact Or.inl ⟨hx, by ext; simpa using hm⟩
    · have hx_last : x (Fin.last (m + 1)) = Fin.last (m + 1) := by ext; simpa using h1
      by_cases hpen : x ((Fin.last m).castSucc) = Fin.last (m + 1)
      exacts [Or.inr (Or.inr ⟨hx, hpen⟩), Or.inr (Or.inl ⟨hx, hx_last, hpen⟩)]
  have hdisj₁₂ : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at hx₁ hx₂; exact hx₁.2.2 hx₂.2
  have hdisj₀ : Disjoint S₀ (S₁ ∪ S₂) := Finset.disjoint_left.mpr fun x hx₀ hx₁₂ ↦ by
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter] at hx₀ hx₁₂
    rcases hx₁₂ with ⟨_, hlast, _⟩ | ⟨hxS, hpen⟩
    · have := hx₀.2.symm.trans hlast; simp [Fin.ext_iff] at this
    · have hle : Fin.last (m + 1) ≤ (Fin.last m).castSucc := by
        simpa [hpen, hx₀.2] using
          (mem_nonDecreasingVacillating.mp hxS).2 (Fin.le_last ((Fin.last m).castSucc))
      have hval : m + 1 ≤ m := hle; omega
  have hcard₀ : S₀.card = (nonDecreasingVacillating (m + 1)).card := by
    symm; refine Finset.card_nbij (fun y ↦ Fin.snoc (Fin.castSucc ∘ y) ((Fin.last m).castSucc))
      (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ snoc_castSucc_injective _ h) (fun x hx ↦ ?_)
    · simp only [S₀, S, Finset.mem_coe, Finset.mem_filter, Fin.snoc_last, and_true]
      exact (snoc_castSucc_mem_nonDecreasingVacillating_iff le_rfl).mpr (Finset.mem_coe.mp hy)
    · simp only [S₀, S, Finset.mem_coe, Finset.mem_filter] at hx
      have hmono := (mem_nonDecreasingVacillating.mp hx.1).2
      obtain ⟨y, hyx⟩ := exists_snoc_castSucc (x := x) fun u ↦ by
        have hle : (x u.castSucc).1 ≤ (x (Fin.last (m + 1))).1 := hmono (Fin.le_last u.castSucc)
        rw [hx.2] at hle; simp only [Fin.val_castSucc, Fin.val_last] at hle; omega
      rw [hx.2] at hyx
      exact ⟨y, Finset.mem_coe.mpr
        ((snoc_castSucc_mem_nonDecreasingVacillating_iff le_rfl).mp (hyx.symm ▸ hx.1)), hyx⟩
  have hcard₁ : S₁.card = (nonDecreasingVacillating (m + 1)).card := by
    symm; refine Finset.card_nbij (fun y ↦ Fin.snoc (Fin.castSucc ∘ y) (Fin.last (m + 1)))
      (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ snoc_castSucc_injective _ h) (fun x hx ↦ ?_)
    · simp only [S₁, S, Finset.mem_coe, Finset.mem_filter, Fin.snoc_last, Fin.snoc_castSucc,
        Function.comp_apply, ne_eq, Fin.castSucc_ne_last, not_false_eq_true, and_self, and_true]
      exact (snoc_castSucc_mem_nonDecreasingVacillating_iff (Fin.le_last _)).mpr
        (Finset.mem_coe.mp hy)
    · simp only [S₁, S, Finset.mem_coe, Finset.mem_filter] at hx
      have hmono := (mem_nonDecreasingVacillating.mp hx.1).2
      obtain ⟨y, hyx⟩ := exists_snoc_castSucc (x := x) fun u ↦ by
        have hle : x u.castSucc ≤ x ((Fin.last m).castSucc) :=
          hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last u))
        have h2 := (x ((Fin.last m).castSucc)).2
        have hne : (x ((Fin.last m).castSucc)).1 ≠ m + 1 := fun heq ↦
          hx.2.2 (by ext; simpa using heq)
        omega
      rw [hx.2.1] at hyx
      exact ⟨y, Finset.mem_coe.mpr
        ((snoc_castSucc_mem_nonDecreasingVacillating_iff (Fin.le_last _)).mp (hyx.symm ▸ hx.1)),
        hyx⟩
  have hcard₂ : S₂.card = (nonDecreasingVacillating m).card := by
    symm; refine Finset.card_nbij liftTwo
      (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ liftTwo_injective m h) (fun x hx ↦ ?_)
    · simp only [S₂, S, Finset.mem_coe, Finset.mem_filter]
      exact ⟨liftTwo_mem_nonDecreasingVacillating (Finset.mem_coe.mp hz), by simp [liftTwo]⟩
    · simp only [S₂, S, Finset.mem_coe, Finset.mem_filter] at hx
      rcases exists_liftTwo_of_penult_eq_last hx.1 hx.2 with ⟨z, hz, hzx⟩
      exact ⟨z, Finset.mem_coe.mpr hz, hzx⟩
  change S.card = _
  rw [hunion, Finset.card_union_of_disjoint hdisj₀, Finset.card_union_of_disjoint hdisj₁₂,
    hcard₀, hcard₁, hcard₂]; ring

/-- Explicit count `|\mathrm{VPF}_3^\uparrow| = 7`. -/
theorem card_nonDecreasingVacillating_three : (nonDecreasingVacillating 3).card = 7 := by
  rw [card_nonDecreasingVacillating_recurrence (by omega), card_nonDecreasingVacillating_two,
    card_nonDecreasingVacillating_one]

/-- Explicit count `|\mathrm{VPF}_4^\uparrow| = 17`. -/
theorem card_nonDecreasingVacillating_four : (nonDecreasingVacillating 4).card = 17 := by
  rw [card_nonDecreasingVacillating_recurrence (by omega), card_nonDecreasingVacillating_three,
    card_nonDecreasingVacillating_two]

/-! ### Continued fraction expansion and convergents of `\sqrt{2}` -/

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma floor_sqrt_two : ⌊Real.sqrt 2⌋ = 1 := by
  rw [Int.floor_eq_iff]; push_cast; exact ⟨one_lt_sqrt_two.le, by linarith [sqrt_two_lt_two]⟩

private lemma fract_sqrt_two : Int.fract (Real.sqrt 2) = Real.sqrt 2 - 1 := by
  rw [Int.fract, floor_sqrt_two, Int.cast_one]

private lemma inv_fract_sqrt_two : (Int.fract (Real.sqrt 2))⁻¹ = Real.sqrt 2 + 1 := by
  rw [fract_sqrt_two]
  refine inv_eq_of_mul_eq_one_right ?_
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

private lemma convergent_add_one (ξ : ℝ) (k : ℕ) :
    (ξ + 1).convergent k = 1 + ξ.convergent k := by
  cases k with
  | zero => simp [Int.floor_add_one, add_comm]
  | succ k => simp [Int.floor_add_one, Int.fract_add_one, add_left_comm, add_assoc]

private lemma convergent_sqrt_two_succ (k : ℕ) :
    (Real.sqrt 2).convergent (k + 1) = 1 + (1 + (Real.sqrt 2).convergent k)⁻¹ := by
  rw [Real.convergent_succ, floor_sqrt_two, inv_fract_sqrt_two, convergent_add_one, Int.cast_one]

private lemma convergent_sqrt_two_pos (k : ℕ) : 0 < (Real.sqrt 2).convergent k := by
  induction k with
  | zero => simp [floor_sqrt_two]
  | succ k ih => rw [convergent_sqrt_two_succ]; positivity

private lemma coprime_add_two_mul_add {a b : ℕ} (h : Nat.Coprime a b) :
    Nat.Coprime (a + 2 * b) (a + b) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.eq_one_of_dvd_one (h.gcd_eq_one ▸ ?_)
  have hd1 : Nat.gcd (a + 2 * b) (a + b) ∣ (a + b) + b := by
    simpa [two_mul, add_assoc] using Nat.gcd_dvd_left (a + 2 * b) (a + b)
  have hd2 : Nat.gcd (a + 2 * b) (a + b) ∣ a + b := Nat.gcd_dvd_right (a + 2 * b) (a + b)
  have hdb : Nat.gcd (a + 2 * b) (a + b) ∣ b := (Nat.dvd_add_right hd2).mp hd1
  exact Nat.dvd_gcd ((Nat.dvd_add_left hdb).mp hd2) hdb

private lemma num_den_convergent_sqrt_two_succ (k : ℕ) :
    ((Real.sqrt 2).convergent (k + 1)).num =
        ((Real.sqrt 2).convergent k).num + 2 * ((Real.sqrt 2).convergent k).den ∧
      (((Real.sqrt 2).convergent (k + 1)).den : ℤ) =
        ((Real.sqrt 2).convergent k).num + ((Real.sqrt 2).convergent k).den := by
  set q := (Real.sqrt 2).convergent k
  set b : ℕ := q.den
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr (convergent_sqrt_two_pos k)
  have hden_pos : 0 < b := q.pos
  set a : ℕ := q.num.natAbs
  have ha_eq : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
  have hq_eq : q = (a : ℚ) / (b : ℚ) := by rw [← Rat.num_div_den q, ← ha_eq, Int.cast_natCast]
  have hval : (Real.sqrt 2).convergent (k + 1) =
      ((a + 2 * b : ℤ) : ℚ) / ((a + b : ℤ) : ℚ) := by
    rw [convergent_sqrt_two_succ]; change 1 + (1 + q)⁻¹ = _; rw [hq_eq]
    have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hab_ne : ((a : ℚ) + b) ≠ 0 := by positivity
    have h1 : (1 : ℚ) + (a : ℚ) / b = ((a : ℚ) + b) / b := by field_simp; ring
    rw [h1, inv_div]; push_cast; field_simp; ring
  have hcop : Nat.Coprime (a + 2 * b : ℤ).natAbs (a + b : ℤ).natAbs := by
    have h1 : (a + 2 * b : ℤ).natAbs = a + 2 * b := by omega
    have h2 : (a + b : ℤ).natAbs = a + b := by omega
    rw [h1, h2]; exact coprime_add_two_mul_add q.reduced
  have hb0 : (0 : ℤ) < a + b := by omega
  rw [hval, Rat.num_div_eq_of_coprime hb0 hcop, Rat.den_div_eq_of_coprime hb0 hcop]
  have hnat : ((a + b : ℤ).natAbs : ℤ) = a + b := Int.natAbs_of_nonneg hb0.le
  exact ⟨by omega, by omega⟩

/-- The `0`-th convergent of `\sqrt{2}` (`1`-indexed first convergent `c_1 = 1 / 1`) has numerator
`1`. -/
theorem num_convergent_sqrt_two_zero : ((Real.sqrt 2).convergent 0).num = 1 := by
  simp [floor_sqrt_two]

/-- The `0`-th convergent of `\sqrt{2}` (`1`-indexed first convergent `c_1 = 1 / 1`) has
denominator `1`. -/
theorem den_convergent_sqrt_two_zero : ((Real.sqrt 2).convergent 0).den = 1 := by
  simp [floor_sqrt_two]

/-- The `1`-st convergent of `\sqrt{2}` (`1`-indexed second convergent `c_2 = 3 / 2`) has numerator
`3`. -/
theorem num_convergent_sqrt_two_one : ((Real.sqrt 2).convergent 1).num = 3 := by
  rw [(num_den_convergent_sqrt_two_succ 0).1, num_convergent_sqrt_two_zero,
    den_convergent_sqrt_two_zero]; norm_num

/-- The `1`-st convergent of `\sqrt{2}` (`1`-indexed second convergent `c_2 = 3 / 2`) has
denominator `2`. -/
theorem den_convergent_sqrt_two_one : ((Real.sqrt 2).convergent 1).den = 2 := by
  have h := (num_den_convergent_sqrt_two_succ 0).2
  rw [num_convergent_sqrt_two_zero, den_convergent_sqrt_two_zero] at h; exact_mod_cast h

/-- Two-step numerator recurrence `p_{k + 2} = 2 p_{k + 1} + p_k` for the convergents of `\sqrt{2}`.
-/
theorem num_convergent_sqrt_two_add_two (k : ℕ) :
    ((Real.sqrt 2).convergent (k + 2)).num =
      2 * ((Real.sqrt 2).convergent (k + 1)).num + ((Real.sqrt 2).convergent k).num := by
  have h1 := num_den_convergent_sqrt_two_succ k
  have h2 : ((Real.sqrt 2).convergent (k + 2)).num =
      ((Real.sqrt 2).convergent (k + 1)).num + 2 * ((Real.sqrt 2).convergent (k + 1)).den :=
    (num_den_convergent_sqrt_two_succ (k + 1)).1
  omega

/-- Two-step denominator recurrence `q_{k + 2} = 2 q_{k + 1} + q_k` for the convergents of
`\sqrt{2}`. -/
theorem den_convergent_sqrt_two_add_two (k : ℕ) :
    ((Real.sqrt 2).convergent (k + 2)).den =
      2 * ((Real.sqrt 2).convergent (k + 1)).den + ((Real.sqrt 2).convergent k).den := by
  have h1 := num_den_convergent_sqrt_two_succ k
  have h2 : (((Real.sqrt 2).convergent (k + 2)).den : ℤ) =
      ((Real.sqrt 2).convergent (k + 1)).num + ((Real.sqrt 2).convergent (k + 1)).den :=
    (num_den_convergent_sqrt_two_succ (k + 1)).2
  zify; omega

/-- The head term of the simple continued fraction `GenContFract.of (Real.sqrt 2)` is `1`. -/
theorem of_sqrt_two_h : (GenContFract.of (Real.sqrt 2)).h = 1 := by
  rw [GenContFract.of_h_eq_floor, floor_sqrt_two, Int.cast_one]

private lemma of_sqrt_two_add_one_s_get (k : ℕ) :
    (GenContFract.of (Real.sqrt 2 + 1)).s.get? k = some ⟨1, 2⟩ := by
  have hfr_ne : Int.fract (Real.sqrt 2 + 1) ≠ 0 := by
    rw [Int.fract_add_one, fract_sqrt_two]; linarith [one_lt_sqrt_two]
  have hinv : (Int.fract (Real.sqrt 2 + 1))⁻¹ = Real.sqrt 2 + 1 := by
    rw [Int.fract_add_one, inv_fract_sqrt_two]
  induction k with
  | zero =>
    change (GenContFract.of (Real.sqrt 2 + 1)).s.head = some ⟨1, 2⟩
    rw [GenContFract.of_s_head hfr_ne, hinv, Int.floor_add_one, floor_sqrt_two]; norm_num
  | succ k ih => rw [GenContFract.of_s_succ, hinv, ih]

private lemma of_sqrt_two_s_get (k : ℕ) :
    (GenContFract.of (Real.sqrt 2)).s.get? k = some ⟨1, 2⟩ := by
  cases k with
  | zero =>
    have hfr_ne : Int.fract (Real.sqrt 2) ≠ 0 := by rw [fract_sqrt_two]; linarith [one_lt_sqrt_two]
    change (GenContFract.of (Real.sqrt 2)).s.head = some ⟨1, 2⟩
    rw [GenContFract.of_s_head hfr_ne, inv_fract_sqrt_two, Int.floor_add_one, floor_sqrt_two]
    norm_num
  | succ k => rw [GenContFract.of_s_succ, inv_fract_sqrt_two, of_sqrt_two_add_one_s_get]

/-- Every partial denominator of `GenContFract.of (Real.sqrt 2)` equals `2`, realizing the infinite
simple continued fraction expansion `\sqrt{2} = [1; 2, 2, 2, \dots]`. -/
theorem partDens_of_sqrt_two_get (k : ℕ) :
    (GenContFract.of (Real.sqrt 2)).partDens.get? k = some 2 :=
  GenContFract.partDen_eq_s_b (of_sqrt_two_s_get k)

/-- For every `k : ℕ`, the `k`-th continuant numerator of `GenContFract.of (Real.sqrt 2)` agrees
with the reduced numerator of `(Real.sqrt 2).convergent k`. -/
theorem nums_of_sqrt_two_eq_num_convergent (k : ℕ) :
    (GenContFract.of (Real.sqrt 2)).nums k = ((Real.sqrt 2).convergent k).num := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [GenContFract.zeroth_num_eq_h, of_sqrt_two_h, num_convergent_sqrt_two_zero, Int.cast_one]
  | one =>
    rw [GenContFract.first_num_eq (of_sqrt_two_s_get 0), of_sqrt_two_h,
      num_convergent_sqrt_two_one]; norm_num
  | more k ih0 ih1 =>
    rw [GenContFract.nums_recurrence (of_sqrt_two_s_get (k + 1)) ih0 ih1,
      num_convergent_sqrt_two_add_two]; push_cast; ring

/-- For every `k : ℕ`, the `k`-th continuant denominator of `GenContFract.of (Real.sqrt 2)` agrees
with the reduced denominator of `(Real.sqrt 2).convergent k`. -/
theorem dens_of_sqrt_two_eq_den_convergent (k : ℕ) :
    (GenContFract.of (Real.sqrt 2)).dens k = ((Real.sqrt 2).convergent k).den := by
  induction k using Nat.twoStepInduction with
  | zero => rw [GenContFract.zeroth_den_eq_one, den_convergent_sqrt_two_zero, Nat.cast_one]
  | one =>
    rw [GenContFract.first_den_eq (of_sqrt_two_s_get 0), den_convergent_sqrt_two_one]; norm_num
  | more k ih0 ih1 =>
    rw [GenContFract.dens_recurrence (of_sqrt_two_s_get (k + 1)) ih0 ih1,
      den_convergent_sqrt_two_add_two]; push_cast; ring

/-- For every `n ≥ 1`, `|\mathrm{VPF}_n^\uparrow|` equals the numerator of the `n`-th convergent
`(Real.sqrt 2).convergent (n - 1)` of the continued fraction of `\sqrt{2}`. -/
theorem card_nonDecreasingVacillating_eq_num_convergent_sqrt_two {n : ℕ} (hn : 1 ≤ n) :
    ((nonDecreasingVacillating n).card : ℤ) = ((Real.sqrt 2).convergent (n - 1)).num := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction k using Nat.twoStepInduction with
  | zero => rw [card_nonDecreasingVacillating_one, num_convergent_sqrt_two_zero]; rfl
  | one => rw [card_nonDecreasingVacillating_two, num_convergent_sqrt_two_one]; rfl
  | more k ih0 ih1 =>
    have hrec := card_nonDecreasingVacillating_recurrence (n := k + 3) (by omega)
    have hsub1 : k + 3 - 1 = k + 2 := by omega
    have hsub2 : k + 3 - 2 = k + 1 := by omega
    rw [hsub1, hsub2] at hrec; rw [hrec]; push_cast
    rw [ih1 (by omega), ih0 (by omega), num_convergent_sqrt_two_add_two]

/-- Real-continuant companion to
`Papers.arxiv_2402_02538.card_nonDecreasingVacillating_eq_num_convergent_sqrt_two`: for `1 ≤ n`,
`|\mathrm{VPF}_n^\uparrow|` equals `(GenContFract.of (Real.sqrt 2)).nums (n - 1)`. -/
theorem card_nonDecreasingVacillating_eq_nums_of_sqrt_two {n : ℕ} (hn : 1 ≤ n) :
    ((nonDecreasingVacillating n).card : ℝ) = (GenContFract.of (Real.sqrt 2)).nums (n - 1) := by
  rw [nums_of_sqrt_two_eq_num_convergent,
    ← card_nonDecreasingVacillating_eq_num_convergent_sqrt_two hn, Int.cast_natCast]

/-- For `1 ≤ n`, the `n`-th convergent `(GenContFract.of (Real.sqrt 2)).convs (n - 1)` has
numerator `|\mathrm{VPF}_n^\uparrow|` over `((Real.sqrt 2).convergent (n - 1)).den`. -/
theorem convs_of_sqrt_two_eq_card_nonDecreasingVacillating_div_den {n : ℕ} (hn : 1 ≤ n) :
    (GenContFract.of (Real.sqrt 2)).convs (n - 1) =
      ((nonDecreasingVacillating n).card : ℝ) / ((Real.sqrt 2).convergent (n - 1)).den := by
  conv_lhs => rw [Real.convs_eq_convergent, ← Rat.num_div_den ((Real.sqrt 2).convergent (n - 1))]
  push_cast
  rw [← card_nonDecreasingVacillating_eq_num_convergent_sqrt_two hn, Int.cast_natCast]

/-! ### Closed-form enumeration formula for `|\mathrm{VPF}_n^\uparrow|` -/

private lemma pow_add_two_of_sub_one_sq {r : ℝ} (h : (r - 1) ^ 2 = 2) (m : ℕ) :
    r ^ (m + 2) = 2 * r ^ (m + 1) + r ^ m := by
  have hr : r ^ 2 = 2 * r + 1 := by linarith
  calc
    r ^ (m + 2) = r ^ m * r ^ 2 := by ring
    _ = r ^ m * (2 * r + 1) := by rw [hr]
    _ = 2 * r ^ (m + 1) + r ^ m := by ring

/-- Closed-form formula for the number of non-decreasing vacillating parking functions of positive
length `n ≥ 1`: `|\mathrm{VPF}_n^\uparrow| = ((1 + \sqrt{2})^n + (1 - \sqrt{2})^n) / 2`. -/
theorem card_nonDecreasingVacillating_eq_sqrt_two_closed_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ((nonDecreasingVacillating n).card : ℝ) =
      ((1 + Real.sqrt 2) ^ n + (1 - Real.sqrt 2) ^ n) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction k using Nat.twoStepInduction with
  | zero => rw [card_nonDecreasingVacillating_one]; norm_num
  | one =>
    rw [card_nonDecreasingVacillating_two]
    have hring : ((1 + Real.sqrt 2) ^ 2 + (1 - Real.sqrt 2) ^ 2) / 2 = 1 + Real.sqrt 2 ^ 2 := by
      ring
    rw [hring, hsq]; norm_num
  | more k ih0 ih1 =>
    have hrec := card_nonDecreasingVacillating_recurrence (n := k + 3) (by omega)
    have hsub1 : k + 3 - 1 = k + 2 := by omega
    have hsub2 : k + 3 - 2 = k + 1 := by omega
    rw [hsub1, hsub2] at hrec
    rw [hrec]; push_cast; rw [ih1 (by omega), ih0 (by omega)]
    have hpos := pow_add_two_of_sub_one_sq (r := 1 + Real.sqrt 2) (by ring_nf; exact hsq) (k + 1)
    have hneg := pow_add_two_of_sub_one_sq (r := 1 - Real.sqrt 2) (by ring_nf; exact hsq) (k + 1)
    linarith

/-- Closed-form formula for the number of non-decreasing vacillating parking functions of every
length `n : ℕ` (including `n = 0`):
`|\mathrm{VPF}_n^\uparrow| = ((1 + \sqrt{2})^n + (1 - \sqrt{2})^n) / 2`. -/
theorem card_nonDecreasingVacillating_eq_sqrt_two_closed (n : ℕ) :
    ((nonDecreasingVacillating n).card : ℝ) =
      ((1 + Real.sqrt 2) ^ n + (1 - Real.sqrt 2) ^ n) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [card_nonDecreasingVacillating_zero]; norm_num
  · exact card_nonDecreasingVacillating_eq_sqrt_two_closed_of_one_le hn

end Papers.arxiv_2402_02538
