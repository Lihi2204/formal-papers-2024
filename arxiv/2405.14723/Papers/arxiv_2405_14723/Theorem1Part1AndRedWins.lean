module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14723.ProbabilityCouplings

/-!
# Almost Sure Non-Emptiness (`thm:1vrho(1)`) and Red Wins (`lem:red wins`, `thm:1vrho(2)`)

This module formalizes the first two parts of `thm:1vrho` together with `lem:red wins` from
`arxiv-2405.14723` (*Competing deterministic growth models in two dimensions*, Janko Gravner and
David Sivakoff) for arbitrary red update period `r > 0`, arbitrary vertical/ball range `ρ ≥ 1`,
arbitrary horizontal blue range `τ ≥ 1`, and arbitrary rate prefactor `a > 0`:

1. **Almost sure eventual non-emptiness (`Theorem1Part1`)**:
   - `eventuallyNonempty_of_exists_nat_add`, `eventuallyNonempty_zero_of_exists_nat`: deterministic
     propagation along `unitE1` whenever `unitE1 ∈ B ∩ R` and some site `(a, 0)` (`a ∈ ℕ`) is
     initially nonempty.
   - `ae_forall_eventuallyNonempty_of_unitE1_mem`, `ae_forall_eventuallyNonempty_ballL1`:
     almost surely every lattice site in `ℤ × ℤ` is eventually nonempty whenever `unitE1 ∈ B ∩ R`
     (in particular for `R = ballL1 ρ` with `1 ≤ ρ`) and `0 < p + q`.
2. **Invariance under inserting/removing `(0, 0)` (`NeighborhoodZeroInvariance`)**:
   - `stateAt_insert_zero_left`, `stateAt_insert_zero_right`, `stateAt_erase_zero_left`,
     `stateAt_erase_zero_right`, `insert_zero_nearestNeighbors_eq_ballL1_one`,
     `stateAt_ballL1_one_eq`, `eventuallyRed_ballL1_one_iff`, `eventuallyBlue_ballL1_one_iff`:
     exact identification between `ballL1 1` and `{unitE1, -unitE1, unitE2, -unitE2}`.
3. **Deterministic barrier criterion (`RedWinsDeterministic`)**:
   - `eventuallyRed_of_red_box_no_blue_barrier`: if `[-M_G, M_G] × {0}` is free of initial blue
     sites for `M_G` covering the horizontal travel horizon of both stages, and some initial red
     site `(x, y) ∈ [0, X] × [0, Y]` avoids `ρ` consecutive horizontal blue strips in
     `[x - W, x + W] × [0, Y]`, then `(0, 0)` becomes red regardless of tie-breaking coins.
4. **Two-stage FKG lower bound and main theorems (`RedWinsProbabilistic`,
   `Theorem1Part2AndRedWins`)**:
   - `liminf_eventuallyRed_oneVsRho_pos`, `tendsto_liminf_eventuallyRed_oneVsRho`: positive
     liminf of `P(0 is eventually red)` as `p → 0⁺` for `q = a * p ^ (1 + ρ / (ρ + 1))` and
     convergence of the liminf to `1` as `a → ∞`.
   - `liminf_eventuallyRed_nearestNeighbors_pos`, `tendsto_liminf_eventuallyRed_nearestNeighbors`:
     specialization to `ρ = 1` and `R = {unitE1, -unitE1, unitE2, -unitE2}` with
     `q = a * p ^ (3 / 2)`.
   - `limsup_eventuallyBlue_oneVsRho_lt_one`, `tendsto_limsup_eventuallyBlue_oneVsRho_zero`:
     `limsup` of `P(0 is eventually blue)` is strictly less than `1` and tends to `0` as `a → ∞`.
   - `exists_theorem1_redWins_nonvacuity_witness`: concrete deterministic and probabilistic
     sharpness witnesses.

## Main declarations

- `Papers.arxiv_2405_14723.eventuallyNonempty_of_exists_nat_add`
- `Papers.arxiv_2405_14723.eventuallyNonempty_zero_of_exists_nat`
- `Papers.arxiv_2405_14723.ae_forall_eventuallyNonempty_of_unitE1_mem`
- `Papers.arxiv_2405_14723.ae_forall_eventuallyNonempty_ballL1`
- `Papers.arxiv_2405_14723.stateAt_insert_zero_left`
- `Papers.arxiv_2405_14723.stateAt_insert_zero_right`
- `Papers.arxiv_2405_14723.stateAt_erase_zero_left`
- `Papers.arxiv_2405_14723.stateAt_erase_zero_right`
- `Papers.arxiv_2405_14723.insert_zero_nearestNeighbors_eq_ballL1_one`
- `Papers.arxiv_2405_14723.stateAt_ballL1_one_eq`
- `Papers.arxiv_2405_14723.eventuallyRed_ballL1_one_iff`
- `Papers.arxiv_2405_14723.eventuallyBlue_ballL1_one_iff`
- `Papers.arxiv_2405_14723.eventuallyRed_of_red_box_no_blue_barrier`
- `Papers.arxiv_2405_14723.liminf_eventuallyRed_oneVsRho_pos`
- `Papers.arxiv_2405_14723.tendsto_liminf_eventuallyRed_oneVsRho`
- `Papers.arxiv_2405_14723.liminf_eventuallyRed_nearestNeighbors_pos`
- `Papers.arxiv_2405_14723.tendsto_liminf_eventuallyRed_nearestNeighbors`
- `Papers.arxiv_2405_14723.limsup_eventuallyBlue_oneVsRho_lt_one`
- `Papers.arxiv_2405_14723.tendsto_limsup_eventuallyBlue_oneVsRho_zero`
- `Papers.arxiv_2405_14723.exists_theorem1_redWins_nonvacuity_witness`

## Source correspondence

Corresponds to `main.tex`:
- Theorem `thm:1vrho(1)` (lines 318-322, 341-351):
  `eventuallyNonempty_zero_of_exists_nat`, `ae_forall_eventuallyNonempty_of_unitE1_mem`,
  `ae_forall_eventuallyNonempty_ballL1`.
- Lemma `lem:red wins` (lines 417-507):
  `stateAt_ballL1_one_eq`, `eventuallyRed_ballL1_one_iff`,
  `liminf_eventuallyRed_nearestNeighbors_pos`, `tendsto_liminf_eventuallyRed_nearestNeighbors`.
- Theorem `thm:1vrho(2)` (lines 325-329, 1034-1050):
  `liminf_eventuallyRed_oneVsRho_pos`, `tendsto_liminf_eventuallyRed_oneVsRho`,
  `limsup_eventuallyBlue_oneVsRho_lt_one`, `tendsto_limsup_eventuallyBlue_oneVsRho_zero`.

## Formalization Notes

In `main.tex` lines 480-483, the event $G$ uses $[-\epsilon \tau r / p, \epsilon \tau r / p]$
without accounting for the distance $\epsilon / (2p)$ when $2 \tau r < 1$. Replacing the bound by
$M_G = \lfloor \epsilon (1 + 2 \tau r) / p \rfloor$ (and including the horizontal step margin
$\tau$ in both $M_G$ and $W$) covers `[0, X]` and the full travel distance for all $r > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2405_14723

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

section Theorem1Part1

private lemma eventuallyNonempty_step {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {v : ℤ × ℤ} (hvB : v ∈ B) (hvR : v ∈ R) {ω : ℤ × ℤ → SiteColor}
    {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ} (hnext : eventuallyNonempty B R r ω coin (x + v)) :
    eventuallyNonempty B R r ω coin x := by
  rw [eventuallyNonempty_iff_eventuallyBlue_or_eventuallyRed] at hnext
  rcases hnext with ⟨t, _, hblue⟩ | ⟨t, _, hred⟩
  · let n : ℕ := ⌊t⌋₊ + 1
    have hlt : t < (n : ℝ) := by push_cast [n]; exact Nat.lt_floor_add_one t
    exact ⟨(n : ℝ), Nat.cast_nonneg n,
      stateAt_ne_empty_of_blue_step hr (Nat.succ_pos _) hlt le_rfl hvB hblue⟩
  · let k : ℕ := ⌊t / r⌋₊ + 1
    have hlt : t < (k : ℝ) * r :=
      (div_lt_iff₀ hr).mp (by push_cast [k]; exact Nat.lt_floor_add_one (t / r))
    exact ⟨(k : ℝ) * r, mul_nonneg (Nat.cast_nonneg k) hr.le,
      stateAt_ne_empty_of_red_step hr (Nat.succ_pos _) hlt le_rfl hvR hred⟩

/-- Deterministic propagation for `thm:1vrho(1)`: if `unitE1 ∈ B ∩ R`, `0 < r`, and some site
`x + (a, 0)` with `a : ℕ` is initially nonempty, then `x` is eventually nonempty. -/
theorem eventuallyNonempty_of_exists_nat_add {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    (hb : unitE1 ∈ B) (hR : unitE1 ∈ R) {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool}
    {x : ℤ × ℤ} (hex : ∃ a : ℕ, ω (x + ((a : ℤ), 0)) ≠ .empty) :
    eventuallyNonempty B R r ω coin x := by
  rcases hex with ⟨a, ha⟩
  induction a generalizing x with
  | zero =>
    rw [Nat.cast_zero, show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, add_zero] at ha
    exact ⟨0, le_rfl, by simpa [stateAt_zero] using ha⟩
  | succ n ih =>
    have hshift : x + (((n + 1 : ℕ) : ℤ), 0) = (x + unitE1) + ((n : ℤ), 0) := by
      ext <;> simp [unitE1_def]; omega
    exact eventuallyNonempty_step hr hb hR (ih (hshift ▸ ha))

/-- Deterministic origin lemma for `thm:1vrho(1)`: if `unitE1 ∈ B ∩ R`, `0 < r`, and some site
`(a, 0)` (`a : ℕ`) is initially nonempty, then `(0, 0)` is eventually nonempty. -/
theorem eventuallyNonempty_zero_of_exists_nat {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    (hb : unitE1 ∈ B) (hR : unitE1 ∈ R) {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool}
    (hex : ∃ a : ℕ, ω ((a : ℤ), 0) ≠ .empty) :
    eventuallyNonempty B R r ω coin (0, 0) :=
  eventuallyNonempty_of_exists_nat_add hr hb hR (by simpa using hex)

private lemma growthMeasure_empty_line_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (x : ℤ × ℤ) (N : ℕ) :
    growthMeasure p q {u | ∀ a : ℕ, a < N → u.1 (x + ((a : ℤ), 0)) = .empty} =
      (ENNReal.ofReal (1 - p - q)) ^ N := by
  have := isProbabilityMeasure_siteColorLaw hp hq hpq
  let S : Finset (ℤ × ℤ) := (Finset.range N).image fun a : ℕ ↦ x + ((a : ℤ), 0)
  have hinj : Function.Injective (fun a : ℕ ↦ x + ((a : ℤ), 0)) := fun a b hab ↦ by
    have h1 : x.1 + (a : ℤ) = x.1 + (b : ℤ) := congrArg Prod.fst hab; omega
  have hcard : S.card = N := by rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hset : {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) |
      ∀ a : ℕ, a < N → u.1 (x + ((a : ℤ), 0)) = .empty} =
      ((S : Set (ℤ × ℤ)).pi (fun _ ↦ {.empty})) ×ˢ Set.univ := by
    ext ⟨ω, coin⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Finset.mem_coe, S, Finset.mem_image,
      Finset.mem_range, Set.mem_singleton_iff, Set.mem_univ, and_true]
    exact ⟨fun h z ⟨a, ha, hz⟩ ↦ hz ▸ h a ha, fun h a ha ↦ h _ ⟨a, ha, rfl⟩⟩
  rw [hset, growthMeasure_def, Measure.prod_prod, measure_univ, mul_one, initConfigMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  simp only [siteColorLaw_empty, Finset.prod_const, hcard]

/-- `thm:1vrho(1)` (general neighborhoods): if `unitE1 ∈ B ∩ R`, `0 < r`, and `0 < p + q`, then
almost surely every site `x ∈ ℤ × ℤ` is eventually nonempty under `growthMeasure p q`. -/
theorem ae_forall_eventuallyNonempty_of_unitE1_mem {B R : Finset (ℤ × ℤ)} {r p q : ℝ}
    (hr : 0 < r) (hb : unitE1 ∈ B) (hR : unitE1 ∈ R)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (hpos : 0 < p + q) :
    ∀ᵐ u ∂(growthMeasure p q), ∀ x : ℤ × ℤ, eventuallyNonempty B R r u.1 u.2 x := by
  rw [ae_all_iff]
  intro x
  rw [ae_iff]
  have hsub : ∀ N : ℕ, {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) |
      ¬ eventuallyNonempty B R r u.1 u.2 x} ⊆
      {u | ∀ a : ℕ, a < N → u.1 (x + ((a : ℤ), 0)) = .empty} := by
    intro N u hne a _
    by_contra hna
    exact hne (eventuallyNonempty_of_exists_nat_add hr hb hR ⟨a, hna⟩)
  have hle : ∀ N : ℕ, growthMeasure p q {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) |
      ¬ eventuallyNonempty B R r u.1 u.2 x} ≤ (ENNReal.ofReal (1 - p - q)) ^ N := fun N ↦
    (measure_mono (hsub N)).trans_eq (growthMeasure_empty_line_eq hp hq hpq x N)
  have hlt1 : ENNReal.ofReal (1 - p - q) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; linarith
  have hzero : growthMeasure p q {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) |
      ¬ eventuallyNonempty B R r u.1 u.2 x} ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) (Filter.Eventually.of_forall hle)
  exact nonpos_iff_eq_zero.mp hzero

/-- `thm:1vrho(1)` (`R = ballL1 ρ`): if `1 ≤ ρ`, `unitE1 ∈ B`, `0 < r`, and `0 < p + q`, then
almost surely every site `x ∈ ℤ × ℤ` is eventually nonempty under `growthMeasure p q`. -/
theorem ae_forall_eventuallyNonempty_ballL1 {B : Finset (ℤ × ℤ)} {ρ : ℕ} {r p q : ℝ}
    (hρ : 1 ≤ ρ) (hr : 0 < r) (hb : unitE1 ∈ B)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (hpos : 0 < p + q) :
    ∀ᵐ u ∂(growthMeasure p q), ∀ x : ℤ × ℤ, eventuallyNonempty B (ballL1 ρ) r u.1 u.2 x :=
  ae_forall_eventuallyNonempty_of_unitE1_mem hr hb (unitE1_mem_ballL1 hρ) hp hq hpq hpos

end Theorem1Part1

section NeighborhoodZeroInvariance

private lemma growthTick_insert_zero_left (B R : Finset (ℤ × ℤ)) (r : ℝ)
    (coin : ℤ × ℤ → Bool) (τ : ℝ) (cfg : ℤ × ℤ → SiteColor) :
    growthTick (insert (0, 0) B) R r coin τ cfg = growthTick B R r coin τ cfg := by
  ext x
  by_cases hx : cfg x = .empty
  · have hB : (∃ b ∈ insert (0, 0) B, cfg (x + b) = .blue) ↔
        (∃ b ∈ B, cfg (x + b) = .blue) :=
      ⟨fun ⟨b, hb, hc⟩ ↦ (Finset.mem_insert.mp hb).elim
        (fun h0 ↦ by
          have hxb : x + b = x := by rw [h0]; ext <;> simp
          rw [hxb, hx] at hc; exact absurd hc (by decide))
        fun hb' ↦ ⟨b, hb', hc⟩, fun ⟨b, hb, hc⟩ ↦ ⟨b, Finset.mem_insert_of_mem hb, hc⟩⟩
    cases h : growthTick B R r coin τ cfg x <;>
      [rw [growthTick_eq_blue_iff] at h ⊢; rw [growthTick_eq_empty_iff] at h ⊢;
        rw [growthTick_eq_red_iff] at h ⊢] <;> simp only [hB] <;> exact h
  · rw [growthTick_of_ne_empty hx, growthTick_of_ne_empty hx]

private lemma growthTick_insert_zero_right (B R : Finset (ℤ × ℤ)) (r : ℝ)
    (coin : ℤ × ℤ → Bool) (τ : ℝ) (cfg : ℤ × ℤ → SiteColor) :
    growthTick B (insert (0, 0) R) r coin τ cfg = growthTick B R r coin τ cfg := by
  ext x
  by_cases hx : cfg x = .empty
  · have hR : (∃ y ∈ insert (0, 0) R, cfg (x + y) = .red) ↔
        (∃ y ∈ R, cfg (x + y) = .red) :=
      ⟨fun ⟨y, hy, hc⟩ ↦ (Finset.mem_insert.mp hy).elim
        (fun h0 ↦ by
          have hxy : x + y = x := by rw [h0]; ext <;> simp
          rw [hxy, hx] at hc; exact absurd hc (by decide))
        fun hy' ↦ ⟨y, hy', hc⟩, fun ⟨y, hy, hc⟩ ↦ ⟨y, Finset.mem_insert_of_mem hy, hc⟩⟩
    cases h : growthTick B R r coin τ cfg x <;>
      [rw [growthTick_eq_blue_iff] at h ⊢; rw [growthTick_eq_empty_iff] at h ⊢;
        rw [growthTick_eq_red_iff] at h ⊢] <;> simp only [hR] <;> exact h
  · rw [growthTick_of_ne_empty hx, growthTick_of_ne_empty hx]

private lemma stateAt_eq_of_growthTick_eq {B₁ R₁ B₂ R₂ : Finset (ℤ × ℤ)} {r : ℝ}
    {coin : ℤ × ℤ → Bool}
    (htick : ∀ τ cfg, growthTick B₁ R₁ r coin τ cfg = growthTick B₂ R₂ r coin τ cfg)
    (ω : ℤ × ℤ → SiteColor) (t : ℝ) :
    stateAt B₁ R₁ r ω coin t = stateAt B₂ R₂ r ω coin t := by
  rw [stateAt_def, stateAt_def]
  suffices h : ∀ (l : List ℝ) (cfg : ℤ × ℤ → SiteColor),
      l.foldl (fun s τ ↦ growthTick B₁ R₁ r coin τ s) cfg =
      l.foldl (fun s τ ↦ growthTick B₂ R₂ r coin τ s) cfg from h _ ω
  intro l; induction l with
  | nil => intro _; rfl
  | cons τ _ ih => intro cfg; rw [List.foldl_cons, List.foldl_cons, htick]; exact ih _

/-- Inserting `(0, 0)` into the blue neighborhood `B` leaves `stateAt` unchanged. -/
theorem stateAt_insert_zero_left (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (t : ℝ) :
    stateAt (insert (0, 0) B) R r ω coin t = stateAt B R r ω coin t :=
  stateAt_eq_of_growthTick_eq (fun τ cfg ↦ growthTick_insert_zero_left B R r coin τ cfg) ω t

/-- Inserting `(0, 0)` into the red neighborhood `R` leaves `stateAt` unchanged. -/
theorem stateAt_insert_zero_right (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (t : ℝ) :
    stateAt B (insert (0, 0) R) r ω coin t = stateAt B R r ω coin t :=
  stateAt_eq_of_growthTick_eq (fun τ cfg ↦ growthTick_insert_zero_right B R r coin τ cfg) ω t

/-- Erasing `(0, 0)` from the blue neighborhood `B` leaves `stateAt` unchanged. -/
theorem stateAt_erase_zero_left (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (t : ℝ) :
    stateAt (B.erase (0, 0)) R r ω coin t = stateAt B R r ω coin t := by
  by_cases h0 : (0, 0) ∈ B
  · rw [← stateAt_insert_zero_left (B.erase (0, 0)), Finset.insert_erase h0]
  · rw [Finset.erase_eq_of_notMem h0]

/-- Erasing `(0, 0)` from the red neighborhood `R` leaves `stateAt` unchanged. -/
theorem stateAt_erase_zero_right (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (t : ℝ) :
    stateAt B (R.erase (0, 0)) r ω coin t = stateAt B R r ω coin t := by
  by_cases h0 : (0, 0) ∈ R
  · rw [← stateAt_insert_zero_right B (R.erase (0, 0)), Finset.insert_erase h0]
  · rw [Finset.erase_eq_of_notMem h0]

/-- Inserting `(0, 0)` into the nearest-neighbor set `{unitE1, -unitE1, unitE2, -unitE2}` yields
`ballL1 1`. -/
lemma insert_zero_nearestNeighbors_eq_ballL1_one :
    insert (0, 0) ({unitE1, -unitE1, unitE2, -unitE2} : Finset (ℤ × ℤ)) = ballL1 1 := by
  ext ⟨a, b⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, mem_ballL1_iff,
    unitE1_def, unitE2_def, Prod.neg_mk, neg_zero]
  omega

/-- `ballL1 1` and `{unitE1, -unitE1, unitE2, -unitE2}` produce identical `stateAt` evolutions. -/
theorem stateAt_ballL1_one_eq (B : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (t : ℝ) :
    stateAt B (ballL1 1) r ω coin t =
      stateAt B {unitE1, -unitE1, unitE2, -unitE2} r ω coin t := by
  rw [← insert_zero_nearestNeighbors_eq_ballL1_one, stateAt_insert_zero_right]

/-- Eventual redness agrees between `ballL1 1` and `{unitE1, -unitE1, unitE2, -unitE2}`. -/
theorem eventuallyRed_ballL1_one_iff (B : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    eventuallyRed B (ballL1 1) r ω coin x ↔
      eventuallyRed B {unitE1, -unitE1, unitE2, -unitE2} r ω coin x := by
  simp only [eventuallyRed_def, stateAt_ballL1_one_eq]

/-- Eventual blueness agrees between `ballL1 1` and `{unitE1, -unitE1, unitE2, -unitE2}`. -/
theorem eventuallyBlue_ballL1_one_iff (B : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    eventuallyBlue B (ballL1 1) r ω coin x ↔
      eventuallyBlue B {unitE1, -unitE1, unitE2, -unitE2} r ω coin x := by
  simp only [eventuallyBlue_def, stateAt_ballL1_one_eq]

end NeighborhoodZeroInvariance

section RedWinsDeterministic

private lemma isChain_horizNbhd_bounds (τ : ℕ) :
    ∀ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []),
      γ.IsChain (fun a b ↦ a - b ∈ horizNbhd τ) →
      (γ.head hγ).2 = (γ.getLast hγ).2 ∧
        |(γ.head hγ).1 - (γ.getLast hγ).1| ≤ ((γ.length - 1 : ℕ) : ℤ) * (τ : ℤ)
  | [], hγ, _ => absurd rfl hγ
  | [a], _, _ => by simp
  | a :: b :: rest, _, hch => by
    rw [List.isChain_cons_cons] at hch
    have hstep := mem_horizNbhd_iff.mp hch.1
    have ih := isChain_horizNbhd_bounds τ (b :: rest) (List.cons_ne_nil b rest) hch.2
    have hhead : (a :: b :: rest).head (List.cons_ne_nil a _) = a := rfl
    have hhead_b : (b :: rest).head (List.cons_ne_nil b rest) = b := rfl
    have hlast : (a :: b :: rest).getLast (List.cons_ne_nil a _) =
        (b :: rest).getLast (List.cons_ne_nil b rest) := rfl
    rw [hhead_b] at ih; rw [hhead, hlast]
    refine ⟨by simp only [Prod.snd_sub] at hstep; omega, ?_⟩
    simp only [Prod.fst_sub] at hstep
    have hlen : ((a :: b :: rest).length - 1 : ℕ) = (b :: rest).length - 1 + 1 := by
      simp [List.length_cons]
    have h1 : |a.1 - b.1| ≤ (τ : ℤ) := abs_le.mpr ⟨hstep.1, hstep.2.1⟩
    have htri : |a.1 - ((b :: rest).getLast (List.cons_ne_nil b rest)).1| ≤
        |a.1 - b.1| + |b.1 - ((b :: rest).getLast (List.cons_ne_nil b rest)).1| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_sub_le a.1 b.1
        (((b :: rest).getLast (List.cons_ne_nil b rest)).1)
    have hcast : (((b :: rest).length - 1 + 1 : ℕ) : ℤ) * (τ : ℤ) =
        (((b :: rest).length - 1 : ℕ) : ℤ) * (τ : ℤ) + (τ : ℤ) := by push_cast; ring
    rw [hlen, hcast]; linarith [ih.2]

private lemma no_blue_in_horizNbhd_of_forall_ne_blue {R : Finset (ℤ × ℤ)} {τ T : ℕ} {r : ℝ}
    (hr : 0 < r) {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {u v : ℤ}
    (hrow : ∀ u₀ : ℤ, |u₀ - u| ≤ ((T + 1 : ℕ) : ℤ) * (τ : ℤ) → ω (u₀, v) ≠ .blue)
    {s : ℝ} (hs0 : 0 ≤ s) (hsT : ⌊s⌋₊ ≤ T) {b : ℤ × ℤ} (hb : b ∈ horizNbhd τ) :
    stateAt (horizNbhd τ) R r ω coin s ((u, v) + b) ≠ .blue := by
  intro hblue
  obtain ⟨γ, hγ, hhead, hlast, hch, hlen, _⟩ :=
    exists_blue_chain_of_stateAt_eq_blue hr hs0 hblue
  obtain ⟨h2, h1⟩ := isChain_horizNbhd_bounds τ γ hγ hch
  have hbm := mem_horizNbhd_iff.mp hb
  have hz2 : (γ.head hγ).2 = v := by rw [h2, hlast]; simp [hbm.2.2]
  have hz1 : |(γ.head hγ).1 - (u + b.1)| ≤ ((T : ℕ) : ℤ) * (τ : ℤ) := by
    rw [hlast] at h1; simp only [Prod.fst_add] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_trans hlen hsT) (Nat.cast_nonneg τ))
  have hb1 : |b.1| ≤ (τ : ℤ) := abs_le.mpr ⟨hbm.1, hbm.2.1⟩
  have htri : |(γ.head hγ).1 - u| ≤ |(γ.head hγ).1 - (u + b.1)| + |b.1| := by
    rw [show (γ.head hγ).1 - u = ((γ.head hγ).1 - (u + b.1)) + b.1 by ring]; exact abs_add_le _ _
  have hbd : |(γ.head hγ).1 - u| ≤ ((T + 1 : ℕ) : ℤ) * (τ : ℤ) := by push_cast; linarith
  exact hrow ((γ.head hγ).1) hbd
    (by rw [show ((γ.head hγ).1, v) = γ.head hγ from Prod.ext rfl hz2.symm]; exact hhead)

private def hasBlueInRow (ω : ℤ × ℤ → SiteColor) (x : ℤ) (W v : ℕ) : Prop :=
  ∃ u : ℤ, |u - x| ≤ (W : ℤ) ∧ ω (u, (v : ℤ)) = .blue

private lemma vertical_red_reach {ρ τ x y W : ℕ} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool}
    (hW : (⌊(y : ℝ) * r⌋₊ + 1) * τ ≤ W) (hred : ω ((x : ℤ), (y : ℤ)) = .red)
    (hrow0 : ¬ hasBlueInRow ω (x : ℤ) W 0)
    (hnoStrip : ∀ k : ℕ, k + ρ ≤ y + 1 →
      ¬ ∀ i ∈ Finset.range ρ, hasBlueInRow ω (x : ℤ) W (k + i)) :
    ∃ m : ℕ, m ≤ y ∧
      stateAt (horizNbhd τ) (ballL1 ρ) r ω coin ((m : ℝ) * r) ((x : ℤ), 0) = .red := by
  have haux : ∀ d v : ℕ, v ≤ y → y - v = d → (v = y ∨ ¬ hasBlueInRow ω (x : ℤ) W v) →
      ∃ m : ℕ, m ≤ d ∧
        stateAt (horizNbhd τ) (ballL1 ρ) r ω coin ((m : ℝ) * r) ((x : ℤ), (v : ℤ)) = .red := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro v hv _ hv_ok
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · exact ⟨0, le_rfl, by rw [show v = y by omega]; simpa [stateAt_zero] using hred⟩
      · have hv_lt : v < y := by omega
        have hnbv : ¬ hasBlueInRow ω (x : ℤ) W v := hv_ok.resolve_left hv_lt.ne
        have hnext : ∃ v' : ℕ, v < v' ∧ v' ≤ y ∧ v' - v ≤ ρ ∧
            (v' = y ∨ ¬ hasBlueInRow ω (x : ℤ) W v') := by
          by_cases hyρ : y ≤ v + ρ
          · exact ⟨y, hv_lt, le_rfl, by omega, Or.inl rfl⟩
          · have hns := hnoStrip (v + 1) (by omega)
            push Not at hns; rcases hns with ⟨i, hi, hnbi⟩
            rw [Finset.mem_range] at hi
            exact ⟨v + 1 + i, by omega, by omega, by omega, Or.inr hnbi⟩
        rcases hnext with ⟨v', hv_v', hv'_y, hstep_le, hv'_ok⟩
        obtain ⟨m', hm'_le, hm'_red⟩ := ih (y - v') (by omega) v' hv'_y rfl hv'_ok
        refine ⟨m' + 1, by omega, ?_⟩
        have hs_lt : (m' : ℝ) * r < ((m' + 1 : ℕ) : ℝ) * r :=
          (mul_lt_mul_iff_left₀ hr).mpr (by exact_mod_cast Nat.lt_succ_self m')
        let dy : ℤ × ℤ := (0, (v' : ℤ) - (v : ℤ))
        have hdy_mem : dy ∈ ballL1 ρ := by
          rw [mem_ballL1_iff]; have : ((v' : ℤ) - (v : ℤ)).natAbs ≤ ρ := by omega
          simpa [dy] using this
        have hxy_eq : ((x : ℤ), (v : ℤ)) + dy = ((x : ℤ), (v' : ℤ)) := by ext <;> simp [dy]
        refine stateAt_eq_red_of_no_blue_step hr (Nat.succ_pos m') hs_lt le_rfl hdy_mem
          (hxy_eq ▸ hm'_red) (fun hb ↦ hnbv ⟨(x : ℤ), by simp, hb⟩) fun b hb s' hs0 hs' ↦ ?_
        have hs'_le : s' ≤ (y : ℝ) * r := le_trans hs'.le (mul_le_mul_of_nonneg_right
          (by exact_mod_cast show m' + 1 ≤ y by omega) hr.le)
        exact no_blue_in_horizNbhd_of_forall_ne_blue hr (T := ⌊(y : ℝ) * r⌋₊)
          (fun u₀ hu₀ hbu ↦ hnbv ⟨u₀, le_trans hu₀ (by exact_mod_cast hW), hbu⟩)
          hs0 (Nat.floor_mono hs'_le) hb
  exact haux y 0 (Nat.zero_le y) (Nat.sub_zero y) (Or.inr hrow0)

private lemma horizontal_red_reach {ρ τ x m M_G : ℕ} (hρ : 1 ≤ ρ) {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool}
    (hred : stateAt (horizNbhd τ) (ballL1 ρ) r ω coin ((m : ℝ) * r) ((x : ℤ), 0) = .red)
    (hM : x + (⌊((m + x : ℕ) : ℝ) * r⌋₊ + 1) * τ ≤ M_G)
    (hG : ∀ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ), ω (u, 0) ≠ .blue) :
    stateAt (horizNbhd τ) (ballL1 ρ) r ω coin (((m + x : ℕ) : ℝ) * r) (0, 0) = .red := by
  have haux : ∀ d : ℕ, d ≤ x →
      stateAt (horizNbhd τ) (ballL1 ρ) r ω coin (((m + d : ℕ) : ℝ) * r)
        (((x : ℤ) - (d : ℤ)), 0) = .red := by
    intro d; induction d with
    | zero => intro _; simpa using hred
    | succ k ih =>
      intro hk_le
      have hk_red := ih (Nat.le_of_succ_le hk_le)
      let u : ℤ := (x : ℤ) - ((k + 1 : ℕ) : ℤ)
      have hs_lt : ((m + k : ℕ) : ℝ) * r < ((m + (k + 1) : ℕ) : ℝ) * r :=
        (mul_lt_mul_iff_left₀ hr).mpr (by exact_mod_cast Nat.lt_succ_self (m + k))
      have hplus : (u, 0) + unitE1 = ((x : ℤ) - (k : ℤ), 0) := by
        ext <;> simp [u, unitE1_def]; omega
      have hM_int : (x : ℤ) + ((⌊((m + x : ℕ) : ℝ) * r⌋₊ + 1 : ℕ) : ℤ) * (τ : ℤ) ≤ (M_G : ℤ) := by
        exact_mod_cast hM
      refine stateAt_eq_red_of_no_blue_step hr (Nat.succ_pos (m + k)) hs_lt le_rfl
        (unitE1_mem_ballL1 hρ) (hplus ▸ hk_red)
        (hG u (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) fun b hb s' hs0 hs' ↦ ?_
      have hs'_le : s' ≤ ((m + x : ℕ) : ℝ) * r := le_trans hs'.le (mul_le_mul_of_nonneg_right
        (by exact_mod_cast show m + (k + 1) ≤ m + x by omega) hr.le)
      exact no_blue_in_horizNbhd_of_forall_ne_blue hr (T := ⌊((m + x : ℕ) : ℝ) * r⌋₊)
        (fun u₀ hu₀ ↦ hG u₀ (have habs := abs_le.mp hu₀; Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        hs0 (Nat.floor_mono hs'_le) hb
  simpa using haux x le_rfl

/-- Deterministic barrier criterion for `lem:red wins` and `thm:1vrho(2)`: if `[-M_G, M_G] × {0}`
is free of initial blue sites, `(x, y) ∈ [0, X] × [0, Y]` is initially red, no `ρ` consecutive
rows in `[0, Y]` contain initial blue sites in `[x - W, x + W]`, and `M_G` covers both the red
box width and the horizontal blue travel distance over `(Y + X) * r`, then `(0, 0)` is eventually
red for every tie-breaking coin assignment. -/
theorem eventuallyRed_of_red_box_no_blue_barrier {ρ τ X Y M_G x y : ℕ}
    (hρ : 1 ≤ ρ) {r : ℝ} (hr : 0 < r) {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool)
    (hx : x ≤ X) (hy : y ≤ Y) (hred : ω ((x : ℤ), (y : ℤ)) = .red)
    (hM : X + (⌊((Y + X : ℕ) : ℝ) * r⌋₊ + 1) * τ ≤ M_G)
    (hG : ∀ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ), ω (u, 0) ≠ .blue)
    (hnoStrip : ∀ k : ℕ, k + ρ ≤ Y + 1 → ¬ ∀ i ∈ Finset.range ρ,
      ∃ u ∈ Finset.Icc ((x : ℤ) - (((⌊(Y : ℝ) * r⌋₊ + 1) * τ : ℕ) : ℤ))
        ((x : ℤ) + (((⌊(Y : ℝ) * r⌋₊ + 1) * τ : ℕ) : ℤ)), ω (u, ((k + i : ℕ) : ℤ)) = .blue) :
    eventuallyRed (horizNbhd τ) (ballL1 ρ) r ω coin (0, 0) := by
  let W : ℕ := (⌊(Y : ℝ) * r⌋₊ + 1) * τ
  have hW_y : (⌊(y : ℝ) * r⌋₊ + 1) * τ ≤ W :=
    Nat.mul_le_mul_right τ (Nat.succ_le_succ
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hy) hr.le)))
  have hW_MG : X + W ≤ M_G := by
    have hfl : ⌊(Y : ℝ) * r⌋₊ ≤ ⌊((Y + X : ℕ) : ℝ) * r⌋₊ := Nat.floor_mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right Y X) hr.le)
    have : W ≤ (⌊((Y + X : ℕ) : ℝ) * r⌋₊ + 1) * τ :=
      Nat.mul_le_mul_right τ (Nat.succ_le_succ hfl)
    omega
  have hrow0 : ¬ hasBlueInRow ω (x : ℤ) W 0 := fun ⟨u, hu, hbu⟩ ↦
    have habs := abs_le.mp hu; hG u (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hbu
  have hnoStrip_y : ∀ k : ℕ, k + ρ ≤ y + 1 →
      ¬ ∀ i ∈ Finset.range ρ, hasBlueInRow ω (x : ℤ) W (k + i) := fun k hk hstrip ↦
    hnoStrip k (le_trans hk (Nat.succ_le_succ hy)) fun i hi ↦
      let ⟨u, hu, hbu⟩ := hstrip i hi; have habs := abs_le.mp hu
      ⟨u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hbu⟩
  obtain ⟨m, hm_le, hm_red⟩ := vertical_red_reach hr hW_y hred hrow0 hnoStrip_y
  have hM_mx : x + (⌊((m + x : ℕ) : ℝ) * r⌋₊ + 1) * τ ≤ M_G := by
    have hfl : ⌊((m + x : ℕ) : ℝ) * r⌋₊ ≤ ⌊((Y + X : ℕ) : ℝ) * r⌋₊ := Nat.floor_mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast show m + x ≤ Y + X by omega) hr.le)
    have : (⌊((m + x : ℕ) : ℝ) * r⌋₊ + 1) * τ ≤ (⌊((Y + X : ℕ) : ℝ) * r⌋₊ + 1) * τ :=
      Nat.mul_le_mul_right τ (Nat.succ_le_succ hfl)
    omega
  exact ⟨((m + x : ℕ) : ℝ) * r, mul_nonneg (Nat.cast_nonneg _) hr.le,
    horizontal_red_reach hρ hr hm_red hM_mx hG⟩

end RedWinsDeterministic

section RedWinsProbabilistic

private def rowHasFalse (x : ℤ) (W row : ℕ) : Set (ℤ × ℤ → Bool) :=
  {ηB | ∃ u ∈ Finset.Icc (x - (W : ℤ)) (x + (W : ℤ)), ηB (u, (row : ℤ)) = false}

private def stripHasFalse (x : ℤ) (W ρ k : ℕ) : Set (ℤ × ℤ → Bool) :=
  ⋂ row ∈ Finset.Ico k (k + ρ), rowHasFalse x W row

private def noBlueStripEvent (x : ℤ) (W Y ρ : ℕ) : Set (ℤ × ℤ → Bool) :=
  (⋃ k ∈ Finset.range (Y + 2 - ρ), stripHasFalse x W ρ k)ᶜ

private lemma measurableSet_forbidBlueLine (M_G : ℕ) :
    MeasurableSet
      {ηB : ℤ × ℤ → Bool | ∀ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ), ηB (u, 0) = true} := by
  rw [show {ηB : ℤ × ℤ → Bool | ∀ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ), ηB (u, 0) = true} =
      ⋂ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ),
        (fun ηB : ℤ × ℤ → Bool ↦ ηB (u, 0)) ⁻¹' {true} by ext ηB; simp]
  exact Finset.measurableSet_biInter _ fun u _ ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply (u, 0))

private lemma measurableSet_rowHasFalse (x : ℤ) (W row : ℕ) :
    MeasurableSet (rowHasFalse x W row) := by
  rw [show rowHasFalse x W row = ⋃ u ∈ Finset.Icc (x - (W : ℤ)) (x + (W : ℤ)),
      (fun ηB : ℤ × ℤ → Bool ↦ ηB (u, (row : ℤ))) ⁻¹' {false} by ext ηB; simp [rowHasFalse]]
  exact Finset.measurableSet_biUnion _ fun u _ ↦
    (measurableSet_singleton false).preimage (measurable_pi_apply (u, (row : ℤ)))

private lemma measurableSet_noBlueStripEvent (x : ℤ) (W Y ρ : ℕ) :
    MeasurableSet (noBlueStripEvent x W Y ρ) :=
  (Finset.measurableSet_biUnion _ fun _ _ ↦
    Finset.measurableSet_biInter _ fun _ _ ↦ measurableSet_rowHasFalse x W _).compl

private lemma isUpperSet_forbidBlueLine (M_G : ℕ) :
    IsUpperSet
      {ηB : ℤ × ℤ → Bool | ∀ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ), ηB (u, 0) = true} :=
  fun _ _ hle h u hu ↦ Bool.eq_true_of_true_le (h u hu ▸ hle (u, 0))

private lemma isLowerSet_rowHasFalse (x : ℤ) (W row : ℕ) :
    IsLowerSet (rowHasFalse x W row) := fun _ _ hle ⟨u, hu, hf⟩ ↦
  ⟨u, hu, Bool.eq_false_iff.mpr fun ht ↦
    absurd (by have h1 := hle (u, (row : ℤ)); rw [hf, ht] at h1; exact h1 : true ≤ false)
      (by decide)⟩

private lemma isUpperSet_noBlueStripEvent (x : ℤ) (W Y ρ : ℕ) :
    IsUpperSet (noBlueStripEvent x W Y ρ) :=
  IsLowerSet.compl (isLowerSet_iUnion₂ fun _ _ ↦ isLowerSet_iInter₂ fun _ _ ↦
    isLowerSet_rowHasFalse x W _)

private lemma bernoulliHomMeasure_forbidBlueLine_ge (p'U : unitInterval) (M_G : ℕ) :
    1 - ((2 * M_G + 1 : ℕ) : ℝ) * (1 - (p'U : ℝ)) ≤
      (bernoulliHomMeasure (ℤ × ℤ) p'U).real
        {ηB | ∀ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ), ηB (u, 0) = true} := by
  let S : Set (ℤ × ℤ → Bool) :=
    {ηB | ∀ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ), ηB (u, 0) = true}
  have hcompl : Sᶜ = ⋃ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ),
      {ηB : ℤ × ℤ → Bool | ηB (u, 0) = false} := by ext ηB; simp [S, and_assoc]
  have hcard : (Finset.Icc (-(M_G : ℤ)) (M_G : ℤ)).card = 2 * M_G + 1 := by
    rw [Int.card_Icc]; omega
  have hub : (bernoulliHomMeasure (ℤ × ℤ) p'U).real Sᶜ ≤
      ((2 * M_G + 1 : ℕ) : ℝ) * (1 - (p'U : ℝ)) := by
    rw [hcompl]; refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
    simp_rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_false]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  linarith [probReal_compl_eq_one_sub (μ := bernoulliHomMeasure (ℤ × ℤ) p'U)
    (measurableSet_forbidBlueLine M_G)]

private lemma bernoulliHomMeasure_noBlueStripEvent_ge (p'U : unitInterval) (x : ℤ)
    {W Y ρ : ℕ} (hρ : 1 ≤ ρ) :
    1 - ((Y + 1 : ℕ) : ℝ) * (((2 * W + 1 : ℕ) : ℝ) * (1 - (p'U : ℝ))) ^ ρ ≤
      (bernoulliHomMeasure (ℤ × ℤ) p'U).real (noBlueStripEvent x W Y ρ) := by
  let μ := bernoulliHomMeasure (ℤ × ℤ) p'U
  have hcard : (Finset.Icc (x - (W : ℤ)) (x + (W : ℤ))).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hrow_le : ∀ row : ℕ,
      μ.real (rowHasFalse x W row) ≤ ((2 * W + 1 : ℕ) : ℝ) * (1 - (p'U : ℝ)) := fun row ↦ by
    rw [show rowHasFalse x W row = ⋃ u ∈ Finset.Icc (x - (W : ℤ)) (x + (W : ℤ)),
        {ηB : ℤ × ℤ → Bool | ηB (u, (row : ℤ)) = false} by ext ηB; simp [rowHasFalse]]
    refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
    dsimp only [μ]; simp_rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_false]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  let rowSet : ℕ → Set (ℤ × ℤ) := fun row ↦ {z : ℤ × ℤ | z.2 = (row : ℤ)}
  have hdisj : Pairwise (fun i j ↦ Disjoint (rowSet i) (rowSet j)) := fun i j hij ↦
    Set.disjoint_left.mpr fun z hi hj ↦ hij (Int.ofNat.inj (hi.symm.trans hj))
  have hmeas_block : ∀ row : ℕ,
      MeasurableSet[TauCeti.Probability.blockSigma (fun c (ηB : ℤ × ℤ → Bool) ↦ ηB c)
        (rowSet row)] (rowHasFalse x W row) := fun row ↦ by
    rw [show rowHasFalse x W row = ⋃ u ∈ Finset.Icc (x - (W : ℤ)) (x + (W : ℤ)),
        (fun ηB : ℤ × ℤ → Bool ↦ ηB (u, (row : ℤ))) ⁻¹' {false} by ext ηB; simp [rowHasFalse]]
    exact Finset.measurableSet_biUnion _ fun u _ ↦ (measurableSet_singleton false).preimage
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun c (ηB : ℤ × ℤ → Bool) ↦ ηB c)
        (show (u, (row : ℤ)) ∈ rowSet row from rfl))
  have hind := bernoulliHomMeasure_iIndepSet_of_disjoint p'U rowSet hdisj
    (rowHasFalse x W) hmeas_block
  have hstrip_le : ∀ k : ℕ,
      μ.real (stripHasFalse x W ρ k) ≤ (((2 * W + 1 : ℕ) : ℝ) * (1 - (p'U : ℝ))) ^ ρ := fun k ↦ by
    rw [show stripHasFalse x W ρ k = ⋂ row ∈ Finset.Ico k (k + ρ), rowHasFalse x W row from rfl,
      measureReal_def, hind.meas_biInter (Finset.Ico k (k + ρ)), ENNReal.toReal_prod]
    calc ∏ row ∈ Finset.Ico k (k + ρ), μ.real (rowHasFalse x W row)
      _ ≤ ∏ _row ∈ Finset.Ico k (k + ρ), (((2 * W + 1 : ℕ) : ℝ) * (1 - (p'U : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun row _ ↦ hrow_le row
      _ = (((2 * W + 1 : ℕ) : ℝ) * (1 - (p'U : ℝ))) ^ ρ := by
          rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hunion_le : μ.real (⋃ k ∈ Finset.range (Y + 2 - ρ), stripHasFalse x W ρ k) ≤
      ((Y + 1 : ℕ) : ℝ) * (((2 * W + 1 : ℕ) : ℝ) * (1 - (p'U : ℝ))) ^ ρ :=
    (measureReal_biUnion_finset_le _ _).trans (calc
      ∑ k ∈ Finset.range (Y + 2 - ρ), μ.real (stripHasFalse x W ρ k)
      _ ≤ ∑ _k ∈ Finset.range (Y + 2 - ρ), (((2 * W + 1 : ℕ) : ℝ) * (1 - (p'U : ℝ))) ^ ρ :=
          Finset.sum_le_sum fun k _ ↦ hstrip_le k
      _ = ((Y + 2 - ρ : ℕ) : ℝ) * (((2 * W + 1 : ℕ) : ℝ) * (1 - (p'U : ℝ))) ^ ρ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((Y + 1 : ℕ) : ℝ) * (((2 * W + 1 : ℕ) : ℝ) * (1 - (p'U : ℝ))) ^ ρ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast show Y + 2 - ρ ≤ Y + 1 by omega)
            (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr p'U.2.2)) ρ))
  have hmU : MeasurableSet (⋃ k ∈ Finset.range (Y + 2 - ρ), stripHasFalse x W ρ k) :=
    Finset.measurableSet_biUnion _ fun _ _ ↦
      Finset.measurableSet_biInter _ fun _ _ ↦ measurableSet_rowHasFalse x W _
  have hcompl := probReal_compl_eq_one_sub (μ := μ) hmU
  change μ.real (noBlueStripEvent x W Y ρ) = _ at hcompl
  linarith

private lemma redFirstNoBlue_subset_eventuallyRed {ρ τ X Y M_G : ℕ} (hρ : 1 ≤ ρ) {r : ℝ}
    (hr : 0 < r) (hMG : X + (⌊((Y + X : ℕ) : ℝ) * r⌋₊ + 1) * τ ≤ M_G) :
    ({u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) |
        (∀ u₀ ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ), u.2 (u₀, 0) = true) ∧
        ∃ z ∈ (rectBox 0 (X : ℤ) 0 (Y : ℤ)).toList,
          u.1 z = true ∧ u.2 ∈ noBlueStripEvent z.1 ((⌊(Y : ℝ) * r⌋₊ + 1) * τ) Y ρ} ×ˢ
        Set.univ) ⊆
      (fun w : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) ↦
          (redFirstNoBlueCombine w.1.1 w.1.2, w.2)) ⁻¹'
        {u | eventuallyRed (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)} := by
  let W : ℕ := (⌊(Y : ℝ) * r⌋₊ + 1) * τ
  rintro ⟨⟨βR, ηB⟩, coin⟩ ⟨⟨hG', z, hzL, hzR, hzH⟩, _⟩
  have hzm := mem_rectBox_iff.mp (by simpa using hzL : z ∈ rectBox 0 (X : ℤ) 0 (Y : ℤ))
  let x : ℕ := z.1.toNat; let y : ℕ := z.2.toNat
  have hx_eq : (x : ℤ) = z.1 := Int.toNat_of_nonneg hzm.1
  have hy_eq : (y : ℤ) = z.2 := Int.toNat_of_nonneg hzm.2.2.1
  have hzR' : βR z = true := hzR
  have hred_xy : redFirstNoBlueCombine βR ηB ((x : ℤ), (y : ℤ)) = .red := by
    rw [show ((x : ℤ), (y : ℤ)) = z from Prod.ext hx_eq hy_eq, redFirstNoBlueCombine_apply]
    simp [hzR']
  have hG_omega : ∀ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ),
      redFirstNoBlueCombine βR ηB (u, 0) ≠ .blue := fun u hu hbu ↦ by
    have htru : ηB (u, 0) = true := hG' u hu
    rw [redFirstNoBlueCombine_apply, htru] at hbu
    by_cases hbr : βR (u, 0) = true <;> simp [hbr] at hbu
  have hnoStrip_omega : ∀ k : ℕ, k + ρ ≤ Y + 1 → ¬ ∀ i ∈ Finset.range ρ,
      ∃ u ∈ Finset.Icc ((x : ℤ) - (W : ℤ)) ((x : ℤ) + (W : ℤ)),
        redFirstNoBlueCombine βR ηB (u, ((k + i : ℕ) : ℤ)) = .blue := fun k hk hstrip ↦ by
    refine hzH (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩)
    refine Set.mem_iInter₂.mpr fun row hrow ↦ ?_
    rw [Finset.mem_Ico] at hrow
    obtain ⟨u, hu, hbu⟩ := hstrip (row - k) (Finset.mem_range.mpr (by omega))
    rw [show k + (row - k) = row by omega, redFirstNoBlueCombine_apply] at hbu
    have hη : ηB (u, (row : ℤ)) = false := by
      cases hbR : βR (u, (row : ℤ)) <;> cases hηB : ηB (u, (row : ℤ)) <;> simp_all
    exact ⟨u, hx_eq ▸ hu, hη⟩
  exact eventuallyRed_of_red_box_no_blue_barrier hρ hr coin (by omega) (by omega) hred_xy hMG
    hG_omega hnoStrip_omega

private lemma redFirstNoBlue_GH_lower_bound {ρ τ : ℕ} (hρ : 1 ≤ ρ) {r p q ε δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) (hpq : p + q ≤ 1)
    (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hG_err : ((2 * ⌊ε * (1 + 2 * (τ : ℝ) * r) / p⌋₊ + 1 : ℕ) : ℝ) * (p / (1 - q)) ≤ δ)
    (hH_err : ((⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊ + 1 : ℕ) : ℝ) *
      (((2 * ((⌊(⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊ : ℝ) * r⌋₊ + 1) * τ) + 1 : ℕ) : ℝ) *
        (p / (1 - q))) ^ ρ ≤ δ)
    (hMG : ⌊ε / (2 * p)⌋₊ + (⌊((⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊ +
      ⌊ε / (2 * p)⌋₊ : ℕ) : ℝ) * r⌋₊ + 1) * τ ≤ ⌊ε * (1 + 2 * (τ : ℝ) * r) / p⌋₊) :
    (1 - δ) ^ 2 * (1 - Real.exp (-q / (p * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) * (ε ^ 2 / 2))) ≤
      (growthMeasure p q).real {u | eventuallyRed (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)} := by
  let X : ℕ := ⌊ε / (2 * p)⌋₊
  let Y : ℕ := ⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊
  let W : ℕ := (⌊(Y : ℝ) * r⌋₊ + 1) * τ
  let M_G : ℕ := ⌊ε * (1 + 2 * (τ : ℝ) * r) / p⌋₊
  let qU : unitInterval := ⟨q, hq, hq1.le⟩
  let p'U : unitInterval :=
    ⟨p / (1 - q), div_nonneg hp.le (sub_pos.mpr hq1).le, (div_le_one (sub_pos.mpr hq1)).mpr
      (by linarith)⟩
  let μR := bernoulliHomMeasure (ℤ × ℤ) qU
  let μB := bernoulliHomMeasure (ℤ × ℤ) (unitInterval.symm p'U)
  let G_ηB : Set (ℤ × ℤ → Bool) :=
    {ηB | ∀ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ), ηB (u, 0) = true}
  let G : Set ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) := Prod.snd ⁻¹' G_ηB
  let F : ℤ × ℤ → Set (ℤ × ℤ → Bool) := fun z ↦ {βR | βR z = true}
  let L : List (ℤ × ℤ) := (rectBox 0 (X : ℤ) 0 (Y : ℤ)).toList
  let H : Set ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) :=
    {u | u.1 ∈ Set.univ ∧ ∃ z ∈ L, u.1 ∈ F z ∧ u.2 ∈ noBlueStripEvent z.1 W Y ρ}
  have hG_upper : IsUpperSet G := fun _ _ hle h ↦ isUpperSet_forbidBlueLine M_G hle.2 h
  have hG_meas : MeasurableSet G := (measurableSet_forbidBlueLine M_G).preimage measurable_snd
  have hH_upper : IsUpperSet H := fun _ _ hle ⟨_, z, hzL, h1, h2⟩ ↦
    ⟨trivial, z, hzL, Bool.eq_true_of_true_le (h1 ▸ hle.1 z),
      isUpperSet_noBlueStripEvent z.1 W Y ρ hle.2 h2⟩
  have hH_meas : MeasurableSet H := by
    rw [show H = ⋃ z ∈ rectBox 0 (X : ℤ) 0 (Y : ℤ),
        ((fun u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ u.1 z) ⁻¹' {true}) ∩
          (Prod.snd ⁻¹' noBlueStripEvent z.1 W Y ρ) by
      ext ⟨βR, ηB⟩
      simp only [H, F, L, Finset.mem_toList, Set.mem_ofPred_eq, Set.mem_univ, true_and,
        Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]]
    exact Finset.measurableSet_biUnion _ fun z _ ↦
      ((measurableSet_singleton true).preimage ((measurable_pi_apply z).comp measurable_fst)).inter
        ((measurableSet_noBlueStripEvent z.1 W Y ρ).preimage measurable_snd)
  have hG_prob : 1 - δ ≤ (μR.prod μB).real G := by
    rw [show G = Set.univ ×ˢ G_ηB from by ext u; simp [G], measureReal_def, Measure.prod_prod,
      measure_univ, one_mul, ← measureReal_def]
    have h1 := bernoulliHomMeasure_forbidBlueLine_ge (unitInterval.symm p'U) M_G
    simp only [unitInterval.coe_symm_eq, sub_sub_cancel] at h1; exact le_trans (by linarith) h1
  have hH_prob : (1 - δ) *
      (1 - Real.exp (-q / (p * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) * (ε ^ 2 / 2))) ≤
      (μR.prod μB).real H := by
    have hν_ge : ∀ z ∈ L, 1 - δ ≤ μB.real (noBlueStripEvent z.1 W Y ρ) := fun z _ ↦ by
      have h1 := bernoulliHomMeasure_noBlueStripEvent_ge (unitInterval.symm p'U) z.1 hρ (W := W)
        (Y := Y)
      simp only [unitInterval.coe_symm_eq, sub_sub_cancel] at h1; exact le_trans (by linarith) h1
    have hprod := prod_measureReal_exists_mem_ge μR μB F (fun z ↦ noBlueStripEvent z.1 W Y ρ)
      (sub_nonneg.mpr hδ1) L Set.univ MeasurableSet.univ
      (fun z _ ↦ (measurableSet_singleton true).preimage (measurable_pi_apply z))
      (fun z _ ↦ measurableSet_noBlueStripEvent z.1 W Y ρ) hν_ge
    have hcard : (rectBox 0 (X : ℤ) 0 (Y : ℤ)).card = (X + 1) * (Y + 1) := by
      rw [rectBox_def, Finset.card_product, Int.card_Icc, Int.card_Icc]; simp
    have hcard_ge : (ε / (2 * p)) * (ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) ≤
        ((X + 1 : ℕ) : ℝ) * ((Y + 1 : ℕ) : ℝ) :=
      mul_le_mul (by push_cast [X]; exact (Nat.lt_floor_add_one _).le)
        (by push_cast [Y]; exact (Nat.lt_floor_add_one _).le)
        (div_nonneg hε.le (Real.rpow_pos_of_pos hp _).le) (Nat.cast_nonneg _)
    have hexp_le : -(qU : ℝ) * ((rectBox 0 (X : ℤ) 0 (Y : ℤ)).card : ℝ) ≤
        -q / (p * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) * (ε ^ 2 / 2) := by
      change -q * ((rectBox 0 (X : ℤ) 0 (Y : ℤ)).card : ℝ) ≤ _
      rw [hcard, Nat.cast_mul, show -q / (p * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) * (ε ^ 2 / 2) =
        -q * ((ε / (2 * p)) * (ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)))) from by ring, neg_mul,
        neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hcard_ge hq)
    have hunion : Set.univ ∩ ⋃ z ∈ L, F z =
        {βR : ℤ × ℤ → Bool | ∃ z ∈ rectBox 0 (X : ℤ) 0 (Y : ℤ), βR z = true} := by
      ext βR; simp [L, F]
    have hred_ge : 1 - Real.exp (-q / (p * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) * (ε ^ 2 / 2)) ≤
        μR.real (Set.univ ∩ ⋃ z ∈ L, F z) := by
      rw [hunion]
      linarith [bernoulliHomMeasure_real_exists_true_ge qU (rectBox 0 (X : ℤ) 0 (Y : ℤ)),
        Real.exp_le_exp.mpr hexp_le]
    exact le_trans (mul_le_mul_of_nonneg_left hred_ge (sub_nonneg.mpr hδ1)) hprod
  have hprod_ge : (1 - δ) ^ 2 *
      (1 - Real.exp (-q / (p * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) * (ε ^ 2 / 2))) ≤
      (μR.prod μB).real (G ∩ H) := by
    have harg : -q / (p * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) * (ε ^ 2 / 2) ≤ 0 := by
      rw [neg_div, neg_mul, neg_nonpos]; positivity
    have hmul := mul_le_mul hG_prob hH_prob
      (mul_nonneg (sub_nonneg.mpr hδ1) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr harg)))
      measureReal_nonneg
    linarith [redFirstNoBlueCombine_fkg_real qU (unitInterval.symm p'U)
      hG_upper hH_upper hG_meas hH_meas]
  let f : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) →
      (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) :=
    fun w ↦ (redFirstNoBlueCombine w.1.1 w.1.2, w.2)
  have hf_meas : Measurable f :=
    (measurable_redFirstNoBlueCombine.comp measurable_fst).prodMk measurable_snd
  let E_red : Set ((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool)) :=
    {u | eventuallyRed (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)}
  have hE_eq : (growthMeasure p q).real E_red =
      ((μR.prod μB).prod fairCoinMeasure).real (f ⁻¹' E_red) := by
    rw [← map_redFirstNoBlueCombine_prod_eq_growthMeasure (qU := qU) (p'U := p'U) hq1 rfl rfl,
      map_measureReal_apply hf_meas
        (measurableSet_eventuallyRed (horizNbhd τ) (ballL1 ρ) hr (0, 0))]
  have hGH_eq : (μR.prod μB).real (G ∩ H) =
      ((μR.prod μB).prod fairCoinMeasure).real ((G ∩ H) ×ˢ Set.univ) := by
    simp only [measureReal_def, Measure.prod_prod, measure_univ, mul_one]
  rw [hE_eq]
  exact hprod_ge.trans (hGH_eq ▸ measureReal_mono fun w hw ↦
    redFirstNoBlue_subset_eventuallyRed hρ hr hMG ⟨⟨hw.1.1, hw.1.2.2⟩, hw.2⟩)

private lemma rpow_one_div_add_rho_div {ρ : ℕ} {p : ℝ} (hp : 0 < p) :
    p ^ (1 / ((ρ : ℝ) + 1)) * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) = p := by
  have hden : ((ρ : ℝ) + 1) ≠ 0 := by positivity
  rw [← Real.rpow_add hp, show 1 / ((ρ : ℝ) + 1) + (ρ : ℝ) / ((ρ : ℝ) + 1) = 1 from by
    field_simp; ring, Real.rpow_one]

private lemma small_p_H_err_bound {ρ τ : ℕ} (hτ : 1 ≤ τ) {r p q ε δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hq1 : q < 1) (h1q : 1 / 2 ≤ 1 - q) (hε : 0 < ε)
    (hr1_ε : p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) ≤ ε)
    (hr1_εr : p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) ≤ ε * r)
    (hε_H : 2 * (10 * r * (τ : ℝ)) ^ ρ * ε ^ (ρ + 1) ≤ δ) :
    ((⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊ + 1 : ℕ) : ℝ) *
      (((2 * ((⌊(⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊ : ℝ) * r⌋₊ + 1) * τ) + 1 : ℕ) : ℝ) *
        (p / (1 - q))) ^ ρ ≤ δ := by
  let Y : ℕ := ⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊
  let W : ℕ := (⌊(Y : ℝ) * r⌋₊ + 1) * τ
  have hpα_pos : 0 < p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := Real.rpow_pos_of_pos hp _
  have hY_le : (Y : ℝ) ≤ ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := Nat.floor_le (by positivity)
  have h1_Y : 1 ≤ ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := (one_le_div hpα_pos).mpr hr1_ε
  have hY1 : ((Y + 1 : ℕ) : ℝ) ≤ 2 * ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by
    push_cast; linarith [show 2 * (ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) =
      2 * ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) from by ring]
  have h1_εr : 1 ≤ ε * r / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := (one_le_div hpα_pos).mpr hr1_εr
  have hW_le : (W : ℝ) ≤ 2 * ε * r * (τ : ℝ) / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by
    have hfl : (⌊(Y : ℝ) * r⌋₊ : ℝ) ≤ (Y : ℝ) * r := Nat.floor_le (by positivity)
    have hYr : (Y : ℝ) * r ≤ ε * r / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) :=
      (mul_le_mul_of_nonneg_right hY_le hr.le).trans_eq (by ring)
    calc (W : ℝ) = ((⌊(Y : ℝ) * r⌋₊ : ℝ) + 1) * (τ : ℝ) := by push_cast [W]; rfl
      _ ≤ (2 * (ε * r / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)))) * (τ : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg τ)
      _ = 2 * ε * r * (τ : ℝ) / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by ring
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have h1_W : 1 ≤ ε * r * (τ : ℝ) / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by
    calc (1 : ℝ) ≤ ε * r / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := h1_εr
      _ ≤ (ε * r / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) * (τ : ℝ) :=
          le_mul_of_one_le_right (by positivity) hτ1
      _ = ε * r * (τ : ℝ) / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by ring
  have h2W1 : ((2 * W + 1 : ℕ) : ℝ) ≤ 5 * ε * r * (τ : ℝ) / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by
    push_cast
    linarith [show 5 * (ε * r * (τ : ℝ) / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) =
      5 * ε * r * (τ : ℝ) / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) from by ring,
      show 2 * (2 * ε * r * (τ : ℝ) / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) =
      4 * (ε * r * (τ : ℝ) / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) from by ring]
  have hp'_le : p / (1 - q) ≤ 2 * p :=
    (div_le_div_of_nonneg_left hp.le (by norm_num) h1q).trans_eq (by ring)
  have hp_div_eq : p / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) = p ^ (1 / ((ρ : ℝ) + 1)) := by
    nth_rw 1 [← rpow_one_div_add_rho_div (ρ := ρ) hp]; exact mul_div_cancel_right₀ _ hpα_pos.ne'
  have hfac2 : ((2 * W + 1 : ℕ) : ℝ) * (p / (1 - q)) ≤
      10 * ε * r * (τ : ℝ) * p ^ (1 / ((ρ : ℝ) + 1)) := by
    calc ((2 * W + 1 : ℕ) : ℝ) * (p / (1 - q))
      _ ≤ (5 * ε * r * (τ : ℝ) / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) * (2 * p) :=
          mul_le_mul h2W1 hp'_le (div_nonneg hp.le (sub_pos.mpr hq1).le) (by positivity)
      _ = 10 * ε * r * (τ : ℝ) * (p / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) := by ring
      _ = 10 * ε * r * (τ : ℝ) * p ^ (1 / ((ρ : ℝ) + 1)) := by rw [hp_div_eq]
  have hpow_le : (((2 * W + 1 : ℕ) : ℝ) * (p / (1 - q))) ^ ρ ≤
      (10 * ε * r * (τ : ℝ)) ^ ρ * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by
    have hpow1 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg hp.le (sub_pos.mpr hq1).le)) hfac2 ρ
    have hp_pow : (p ^ (1 / ((ρ : ℝ) + 1))) ^ ρ = p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by
      rw [← Real.rpow_natCast (p ^ (1 / ((ρ : ℝ) + 1))) ρ, ← Real.rpow_mul hp.le]
      congr 1; ring
    exact hpow1.trans_eq (by rw [mul_pow, hp_pow])
  calc ((Y + 1 : ℕ) : ℝ) * (((2 * W + 1 : ℕ) : ℝ) * (p / (1 - q))) ^ ρ
    _ ≤ (2 * ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) *
        ((10 * ε * r * (τ : ℝ)) ^ ρ * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) :=
        mul_le_mul hY1 hpow_le (pow_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg hp.le (sub_pos.mpr hq1).le)) ρ) (by positivity)
    _ = 2 * (10 * r * (τ : ℝ)) ^ ρ * ε ^ (ρ + 1) := by
        rw [mul_pow, pow_succ]; field_simp [hpα_pos.ne']; ring
    _ ≤ δ := hε_H

private lemma small_p_MG_bound {ρ τ : ℕ} {r p ε : ℝ} (hr : 0 < r) (hp : 0 < p) (hε : 0 < ε)
    (hr2_half : p ^ (1 / ((ρ : ℝ) + 1)) ≤ 1 / 2)
    (hp_MG : p ≤ ε * (1 / 2 + (τ : ℝ) * r) / ((τ : ℝ) + 1)) :
    ⌊ε / (2 * p)⌋₊ + (⌊((⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊ +
      ⌊ε / (2 * p)⌋₊ : ℕ) : ℝ) * r⌋₊ + 1) * τ ≤ ⌊ε * (1 + 2 * (τ : ℝ) * r) / p⌋₊ := by
  have hpα_pos : 0 < p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := Real.rpow_pos_of_pos hp _
  have h2p_le : 2 * p ≤ p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by
    calc 2 * p = 2 * (p ^ (1 / ((ρ : ℝ) + 1)) * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) := by
          rw [rpow_one_div_add_rho_div hp]
      _ ≤ 2 * ((1 / 2) * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr2_half hpα_pos.le) (by norm_num)
      _ = p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by ring
  have hY_half : (⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊ : ℝ) ≤ ε / (2 * p) :=
    le_trans (Nat.floor_le (by positivity))
      (div_le_div_of_nonneg_left hε.le (by positivity) h2p_le)
  have hX_half : (⌊ε / (2 * p)⌋₊ : ℝ) ≤ ε / (2 * p) := Nat.floor_le (by positivity)
  have hYX : ((⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊ + ⌊ε / (2 * p)⌋₊ : ℕ) : ℝ) ≤ ε / p := by
    push_cast; linarith [show ε / (2 * p) + ε / (2 * p) = ε / p from by ring]
  have hfl : (⌊((⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊ +
      ⌊ε / (2 * p)⌋₊ : ℕ) : ℝ) * r⌋₊ : ℝ) ≤ (ε / p) * r :=
    le_trans (Nat.floor_le (by positivity)) (mul_le_mul_of_nonneg_right hYX hr.le)
  have hLHS_le : ((⌊ε / (2 * p)⌋₊ + (⌊((⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊ +
      ⌊ε / (2 * p)⌋₊ : ℕ) : ℝ) * r⌋₊ + 1) * τ : ℕ) : ℝ) ≤
      ε * (1 / 2 + (τ : ℝ) * r) / p + (τ : ℝ) := by
    push_cast at hfl ⊢
    have hmul : (⌊((⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊ + ⌊ε / (2 * p)⌋₊ : ℝ)) * r⌋₊ +
        (1 : ℝ)) * (τ : ℝ) ≤ ((ε / p) * r + 1) * (τ : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg τ)
    linarith [show ε / (2 * p) + ((ε / p) * r + 1) * (τ : ℝ) =
      ε * (1 / 2 + (τ : ℝ) * r) / p + (τ : ℝ) from by ring]
  have hτ_le : (τ : ℝ) + 1 ≤ ε * (1 / 2 + (τ : ℝ) * r) / p := by
    rw [le_div_iff₀ hp]
    calc ((τ : ℝ) + 1) * p = p * ((τ : ℝ) + 1) := mul_comm _ _
      _ ≤ ε * (1 / 2 + (τ : ℝ) * r) :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < (τ : ℝ) + 1)).mp hp_MG
  have hlt_MG : ε * (1 / 2 + (τ : ℝ) * r) / p + (τ : ℝ) <
      (⌊ε * (1 + 2 * (τ : ℝ) * r) / p⌋₊ : ℝ) := by
    have hfl' := Nat.lt_floor_add_one (ε * (1 + 2 * (τ : ℝ) * r) / p)
    have heq : ε * (1 + 2 * (τ : ℝ) * r) / p = 2 * (ε * (1 / 2 + (τ : ℝ) * r) / p) := by ring
    linarith
  exact (show ⌊ε / (2 * p)⌋₊ + (⌊((⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊ +
      ⌊ε / (2 * p)⌋₊ : ℕ) : ℝ) * r⌋₊ + 1) * τ < ⌊ε * (1 + 2 * (τ : ℝ) * r) / p⌋₊ from by
    exact_mod_cast lt_of_le_of_lt hLHS_le hlt_MG).le

private lemma eventually_redWins_lower_bound {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, 0 < a →
      ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0),
        (1 - δ) ^ 2 * (1 - Real.exp (-a * ε ^ 2 / 2)) ≤
          (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
            {u | eventuallyRed (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)} := by
  let C_G : ℝ := 6 * (1 + 2 * (τ : ℝ) * r)
  let C_H : ℝ := 2 * (10 * r * (τ : ℝ)) ^ ρ
  have hCG_pos : 0 < C_G := by positivity
  have hCH_pos : 0 < C_H := by positivity
  let ε : ℝ := min (δ / C_G) (min 1 (δ / C_H))
  have hε_pos : 0 < ε := lt_min (div_pos hδ0 hCG_pos) (lt_min one_pos (div_pos hδ0 hCH_pos))
  have hε_G : ε * C_G ≤ δ :=
    le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hCG_pos.le)
      (div_mul_cancel₀ δ hCG_pos.ne').le
  have hε_H : C_H * ε ^ (ρ + 1) ≤ δ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one hε_pos.le
        (le_trans (min_le_right _ _) (min_le_left _ _)) (Nat.succ_ne_zero ρ)) hCH_pos.le)
      (le_trans (mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_right _ _))
        hCH_pos.le) (mul_div_cancel₀ δ hCH_pos.ne').le)
  refine ⟨ε, hε_pos, fun a ha ↦ ?_⟩
  let F := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have ht_id : Filter.Tendsto (fun p : ℝ ↦ p) F (nhds 0) :=
    Filter.Tendsto.mono_left Filter.tendsto_id nhdsWithin_le_nhds
  have ht_rpow1 := ht_id.rpow_const_nhds_zero (by positivity : 0 < (ρ : ℝ) / ((ρ : ℝ) + 1))
  have ht_rpow2 := ht_id.rpow_const_nhds_zero (by positivity : 0 < 1 / ((ρ : ℝ) + 1))
  have ht_q : Filter.Tendsto (fun p : ℝ ↦ a * p ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1))) F (nhds 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul
      (ht_id.rpow_const_nhds_zero (by positivity : 0 < 1 + (ρ : ℝ) / ((ρ : ℝ) + 1)))
  filter_upwards [eventually_mem_nhdsWithin,
    ht_id.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    ht_q.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    ht_id.eventually_le_const (by positivity : 0 < ε * (1 + 2 * (τ : ℝ) * r)),
    ht_rpow1.eventually_le_const hε_pos,
    ht_rpow1.eventually_le_const (mul_pos hε_pos hr),
    ht_rpow2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    ht_id.eventually_le_const (by positivity : 0 < ε * (1 / 2 + (τ : ℝ) * r) / ((τ : ℝ) + 1))]
    with p hp_mem hp_half hq_half hp_G hr1_ε hr1_εr hr2_half hp_MG
  have hp : 0 < p := Set.mem_Ioi.mp hp_mem
  let q : ℝ := a * p ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1))
  have hq1 : q < 1 := lt_of_le_of_lt hq_half (by norm_num)
  have hp'_le : p / (1 - q) ≤ 2 * p :=
    (div_le_div_of_nonneg_left hp.le (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : 1 / 2 ≤ 1 - q)).trans_eq (by ring)
  have hG_err : ((2 * ⌊ε * (1 + 2 * (τ : ℝ) * r) / p⌋₊ + 1 : ℕ) : ℝ) * (p / (1 - q)) ≤ δ := by
    have hfl : (⌊ε * (1 + 2 * (τ : ℝ) * r) / p⌋₊ : ℝ) ≤ ε * (1 + 2 * (τ : ℝ) * r) / p :=
      Nat.floor_le (by positivity)
    have hp1 : 1 ≤ ε * (1 + 2 * (τ : ℝ) * r) / p := (one_le_div hp).mpr hp_G
    have h1 : ((2 * ⌊ε * (1 + 2 * (τ : ℝ) * r) / p⌋₊ + 1 : ℕ) : ℝ) ≤
        3 * (ε * (1 + 2 * (τ : ℝ) * r) / p) := by push_cast; linarith
    have h2 := mul_le_mul h1 hp'_le (div_nonneg hp.le (sub_pos.mpr hq1).le) (by positivity)
    have h3 : 3 * (ε * (1 + 2 * (τ : ℝ) * r) / p) * (2 * p) = ε * C_G := by
      dsimp only [C_G]; field_simp [hp.ne']; norm_num
    exact le_trans h2 (h3 ▸ hε_G)
  have hmain := redFirstNoBlue_GH_lower_bound hρ hr hp (by positivity) hq1 (by linarith) hδ1.le
    hε_pos hG_err (small_p_H_err_bound hτ hr hp hq1 (by linarith) hε_pos hr1_ε hr1_εr hε_H)
    (small_p_MG_bound hr hp hε_pos hr2_half hp_MG)
  have hpα_pos : 0 < p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := Real.rpow_pos_of_pos hp _
  have hexp_eq : -q / (p * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) * (ε ^ 2 / 2) = -a * ε ^ 2 / 2 := by
    dsimp only [q]; rw [Real.rpow_add hp, Real.rpow_one]
    field_simp [hp.ne', hpα_pos.ne']
  rw [hexp_eq] at hmain
  simpa [q] using hmain

end RedWinsProbabilistic

section Theorem1Part2AndRedWins

private lemma eventually_small_p_isProbabilityMeasure (ρ : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ p ∧ 0 ≤ a * p ^ (1 + (ρ : ℝ) / (ρ + 1)) ∧
        p + a * p ^ (1 + (ρ : ℝ) / (ρ + 1)) ≤ 1 := by
  let F := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have ht_id : Filter.Tendsto (fun p : ℝ ↦ p) F (nhds 0) :=
    Filter.Tendsto.mono_left Filter.tendsto_id nhdsWithin_le_nhds
  have ht_q : Filter.Tendsto (fun p : ℝ ↦ a * p ^ (1 + (ρ : ℝ) / ((ρ : ℝ) + 1))) F (nhds 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul (ht_id.rpow_const_nhds_zero (by positivity))
  filter_upwards [eventually_mem_nhdsWithin,
    ht_id.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    ht_q.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with p hp_mem hp_half hq_half
  have hp : 0 ≤ p := (Set.mem_Ioi.mp hp_mem).le
  exact ⟨hp, by positivity, by linarith⟩

private lemma growthMeasure_real_eventuallyRed_le_one (B R : Finset (ℤ × ℤ)) (r : ℝ)
    (ρ : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
        {u | eventuallyRed B R r u.1 u.2 (0, 0)} ≤ 1 := by
  filter_upwards [eventually_small_p_isProbabilityMeasure ρ ha] with p ⟨hp, hq, hpq⟩
  have := isProbabilityMeasure_growthMeasure hp hq hpq
  exact measureReal_le_one

private lemma nhdsWithin_Ioi_zero_neBot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)

/-- Lower bound for `thm:1vrho(2)` and `lem:red wins`: for `1 ≤ ρ`, `1 ≤ τ`, `r > 0`, and `a > 0`,
`liminf_{p → 0⁺} P_{p, a p^{1 + ρ/(ρ+1)}}(0 is eventually red) > 0`. -/
theorem liminf_eventuallyRed_oneVsRho_pos {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    0 < Filter.liminf (fun p ↦ (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
      {u | eventuallyRed (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0)) := by
  have := nhdsWithin_Ioi_zero_neBot
  obtain ⟨ε, hε, hbound⟩ := eventually_redWins_lower_bound hρ hτ hr (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let c : ℝ := (1 - (1 / 2 : ℝ)) ^ 2 * (1 - Real.exp (-a * ε ^ 2 / 2))
  have hc_pos : 0 < c := by
    have : Real.exp (-a * ε ^ 2 / 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [show 0 < a * ε ^ 2 / 2 by positivity])
    dsimp only [c]; nlinarith
  have hcb : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).IsCoboundedUnder (· ≥ ·)
      (fun p ↦ (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
        {u | eventuallyRed (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)}) :=
    (Filter.isBoundedUnder_of_eventually_le (growthMeasure_real_eventuallyRed_le_one
      (horizNbhd τ) (ballL1 ρ) r ρ ha)).isCoboundedUnder_ge
  exact lt_of_lt_of_le hc_pos (Filter.le_liminf_of_le hcb (hbound a ha))

/-- Convergence of the `liminf` in `thm:1vrho(2)` and `lem:red wins`: for `1 ≤ ρ`, `1 ≤ τ`, and
`r > 0`, `liminf_{p → 0⁺} P_{p, a p^{1 + ρ/(ρ+1)}}(0 is eventually red) → 1` as `a → ∞`. -/
theorem tendsto_liminf_eventuallyRed_oneVsRho {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun a ↦ Filter.liminf (fun p ↦
        (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
          {u | eventuallyRed (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0))) Filter.atTop (nhds 1) := by
  have := nhdsWithin_Ioi_zero_neBot
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ : ℝ := min (η / 4) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨ε, hε, hbound⟩ := eventually_redWins_lower_bound hρ hτ hr hδ0
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have h_exp : ∀ᶠ a : ℝ in Filter.atTop, 0 < a ∧ Real.exp (-a * ε ^ 2 / 2) ≤ δ := by
    have ht_lin : Filter.Tendsto (fun a : ℝ ↦ -a * ε ^ 2 / 2) Filter.atTop Filter.atBot := by
      rw [show (fun a : ℝ ↦ -a * ε ^ 2 / 2) = fun a ↦ -(ε ^ 2 / 2) * a from by ext a; ring]
      exact Filter.Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr (by positivity)) Filter.tendsto_id
    exact (Filter.eventually_gt_atTop 0).and
      ((Real.tendsto_exp_atBot.comp ht_lin).eventually_le_const hδ0)
  rcases Filter.eventually_atTop.mp h_exp with ⟨A, hA⟩
  refine ⟨A, fun a haA ↦ ?_⟩
  rcases hA a haA with ⟨ha, hexp_le⟩
  let f : ℝ → ℝ := fun p ↦ (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
    {u | eventuallyRed (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)}
  have hle1_ev := growthMeasure_real_eventuallyRed_le_one (horizNbhd τ) (ballL1 ρ) r ρ ha
  have hbdd_ge : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).IsBoundedUnder (· ≥ ·) f :=
    Filter.isBoundedUnder_of_eventually_ge (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
  have hcb_ge : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).IsCoboundedUnder (· ≥ ·) f :=
    (Filter.isBoundedUnder_of_eventually_le hle1_ev).isCoboundedUnder_ge
  have hlim_le : Filter.liminf f (nhdsWithin 0 (Set.Ioi 0)) ≤ 1 :=
    Filter.liminf_le_of_le hbdd_ge fun _ hb ↦
      let ⟨_, hp1, hp2⟩ := (hb.and hle1_ev).exists; hp2.trans' hp1
  have hlim_ge : (1 - δ) ^ 3 ≤ Filter.liminf f (nhdsWithin 0 (Set.Ioi 0)) := by
    have h1 : (1 - δ) ^ 3 ≤ (1 - δ) ^ 2 * (1 - Real.exp (-a * ε ^ 2 / 2)) :=
      (show (1 - δ) ^ 3 = (1 - δ) ^ 2 * (1 - δ) from by ring).trans_le
        (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
    exact le_trans h1 (Filter.le_liminf_of_le hcb_ge (hbound a ha))
  have hcube : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by
    have h3 : (1 - δ) ^ 3 - (1 - 3 * δ) = δ ^ 2 * (3 - δ) := by ring
    have : 0 ≤ δ ^ 2 * (3 - δ) :=
      mul_nonneg (sq_nonneg δ) (by linarith [min_le_right (η / 4) (1 / 2)])
    linarith
  have h3δ : 3 * δ < η := by linarith [min_le_left (η / 4) (1 / 2)]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma growthMeasure_real_nearestNeighbors_eq (τ : ℕ) (r a p : ℝ) :
    (growthMeasure p (a * p ^ (3 / 2 : ℝ))).real
        {u | eventuallyRed (horizNbhd τ) {unitE1, -unitE1, unitE2, -unitE2} r u.1 u.2 (0, 0)} =
      (growthMeasure p (a * p ^ (1 + ((1 : ℕ) : ℝ) / ((1 : ℕ) + 1)))).real
        {u | eventuallyRed (horizNbhd τ) (ballL1 1) r u.1 u.2 (0, 0)} := by
  rw [show (3 / 2 : ℝ) = 1 + ((1 : ℕ) : ℝ) / ((1 : ℕ) + 1) by norm_num]
  congr 2; ext u; exact (eventuallyRed_ballL1_one_iff (horizNbhd τ) r u.1 u.2 (0, 0)).symm

/-- `lem:red wins` (positive `liminf`): for `R = {unitE1, -unitE1, unitE2, -unitE2}`,
`B = horizNbhd τ` (`1 ≤ τ`), arbitrary `r > 0`, and `q = a * p ^ (3 / 2)` (`a > 0`),
`liminf_{p → 0⁺} P(0 is eventually red) > 0`. -/
theorem liminf_eventuallyRed_nearestNeighbors_pos {τ : ℕ} (hτ : 1 ≤ τ) {r a : ℝ}
    (hr : 0 < r) (ha : 0 < a) :
    0 < Filter.liminf (fun p ↦ (growthMeasure p (a * p ^ (3 / 2 : ℝ))).real
      {u | eventuallyRed (horizNbhd τ) {unitE1, -unitE1, unitE2, -unitE2} r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0)) := by
  simp_rw [growthMeasure_real_nearestNeighbors_eq]
  exact liminf_eventuallyRed_oneVsRho_pos (ρ := 1) le_rfl hτ hr ha

/-- `lem:red wins` (`liminf → 1` as `a → ∞`): for `R = {unitE1, -unitE1, unitE2, -unitE2}`,
`B = horizNbhd τ` (`1 ≤ τ`), and arbitrary `r > 0`, `liminf_{p → 0⁺} P_{p, a p^{3/2}}(0 is
eventually red) → 1` as `a → ∞`. -/
theorem tendsto_liminf_eventuallyRed_nearestNeighbors {τ : ℕ} (hτ : 1 ≤ τ) {r : ℝ}
    (hr : 0 < r) :
    Filter.Tendsto (fun a ↦ Filter.liminf (fun p ↦ (growthMeasure p (a * p ^ (3 / 2 : ℝ))).real
      {u | eventuallyRed (horizNbhd τ) {unitE1, -unitE1, unitE2, -unitE2} r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0))) Filter.atTop (nhds 1) := by
  simp_rw [growthMeasure_real_nearestNeighbors_eq]
  exact tendsto_liminf_eventuallyRed_oneVsRho (ρ := 1) le_rfl hτ hr

private lemma limsup_eventuallyBlue_le_one_sub_liminf_eventuallyRed {ρ τ : ℕ} {r a : ℝ}
    (hr : 0 < r) (ha : 0 < a) :
    0 ≤ Filter.limsup (fun p ↦ (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
        {u | eventuallyBlue (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)})
        (nhdsWithin 0 (Set.Ioi 0)) ∧
      Filter.limsup (fun p ↦ (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
        {u | eventuallyBlue (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)})
        (nhdsWithin 0 (Set.Ioi 0)) ≤
      1 - Filter.liminf (fun p ↦ (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
        {u | eventuallyRed (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)})
        (nhdsWithin 0 (Set.Ioi 0)) := by
  have := nhdsWithin_Ioi_zero_neBot
  let F := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let fB : ℝ → ℝ := fun p ↦ (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
    {u | eventuallyBlue (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)}
  let fR : ℝ → ℝ := fun p ↦ (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
    {u | eventuallyRed (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)}
  have hsum_ev : ∀ᶠ p in F, fB p + fR p ≤ 1 := by
    filter_upwards [eventually_small_p_isProbabilityMeasure ρ ha] with p ⟨hp, hq, hpq⟩
    have := isProbabilityMeasure_growthMeasure hp hq hpq
    have hdisj : Disjoint {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) |
        eventuallyBlue (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)}
        {u | eventuallyRed (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)} :=
      Set.disjoint_left.mpr fun _ hb hred ↦ not_eventuallyBlue_and_eventuallyRed hr ⟨hb, hred⟩
    dsimp only [fB, fR]
    rw [← measureReal_union hdisj (measurableSet_eventuallyRed (horizNbhd τ) (ballL1 ρ) hr (0, 0))]
    exact measureReal_le_one
  have hfB_bdd : F.IsBoundedUnder (· ≤ ·) fB := Filter.isBoundedUnder_of_eventually_le (a := 1)
    (hsum_ev.mono fun p hp ↦ by linarith [show 0 ≤ fR p from measureReal_nonneg])
  have hfB_cb : F.IsCoboundedUnder (· ≤ ·) fB :=
    (Filter.isBoundedUnder_of_eventually_ge
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)).isCoboundedUnder_le
  have hfR_bdd : F.IsBoundedUnder (· ≥ ·) fR :=
    Filter.isBoundedUnder_of_eventually_ge (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
  refine ⟨Filter.le_limsup_of_frequently_le
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg).frequently hfB_bdd, ?_⟩
  refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
  have hev_lt :=
    Filter.eventually_lt_of_lt_liminf (by linarith : 1 - z < Filter.liminf fR F) hfR_bdd
  exact Filter.limsup_le_of_le hfB_cb (by filter_upwards [hsum_ev, hev_lt] with p h1 h2; linarith)

/-- `thm:1vrho(2)` (strict `< 1` `limsup`): for `1 ≤ ρ`, `1 ≤ τ`, `r > 0`, and `a > 0`,
`limsup_{p → 0⁺} P_{p, a p^{1 + ρ/(ρ+1)}}(0 is eventually blue) < 1`. -/
theorem limsup_eventuallyBlue_oneVsRho_lt_one {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    Filter.limsup (fun p ↦ (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
      {u | eventuallyBlue (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0)) < 1 := by
  have hpos := liminf_eventuallyRed_oneVsRho_pos hρ hτ hr ha
  have hle := (limsup_eventuallyBlue_le_one_sub_liminf_eventuallyRed (ρ := ρ) (τ := τ) hr ha).2
  linarith

/-- `thm:1vrho(2)` (`limsup → 0` as `a → ∞`): for `1 ≤ ρ`, `1 ≤ τ`, and `r > 0`,
`limsup_{p → 0⁺} P_{p, a p^{1 + ρ/(ρ+1)}}(0 is eventually blue) → 0` as `a → ∞`. -/
theorem tendsto_limsup_eventuallyBlue_oneVsRho_zero {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun a ↦ Filter.limsup (fun p ↦
        (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
          {u | eventuallyBlue (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0))) Filter.atTop (nhds 0) := by
  have ht_sub : Filter.Tendsto (fun a ↦ 1 - Filter.liminf (fun p ↦
      (growthMeasure p (a * p ^ (1 + (ρ : ℝ) / (ρ + 1)))).real
        {u | eventuallyRed (horizNbhd τ) (ballL1 ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_liminf_eventuallyRed_oneVsRho hρ hτ hr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_sub ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with a ha
    exact (limsup_eventuallyBlue_le_one_sub_liminf_eventuallyRed (ρ := ρ) (τ := τ) hr ha).1
  · filter_upwards [Filter.eventually_gt_atTop 0] with a ha
    exact (limsup_eventuallyBlue_le_one_sub_liminf_eventuallyRed (ρ := ρ) (τ := τ) hr ha).2

/-- Concrete non-vacuity and sharpness witness for `Theorem1Part1AndRedWins`:
1. With `ρ = 2, τ = 1, r = 1`, an initial configuration `ω₁` having `.red` at `(1, 2)` and an
   intervening `.blue` site at `(1, 1)` still satisfies `eventuallyRed (horizNbhd 1) (ballL1 2) 1`
   at `(0, 0)` for every tie-breaking coin assignment.
2. On the same neighborhoods, `ω₂` with `.blue` at `(0, 0)` satisfies `eventuallyBlue` and
   `¬ eventuallyRed` at `(0, 0)`.
3. Sharpness of `0 < p + q` in `thm:1vrho(1)`: under `growthMeasure 0 0`, almost surely `(0, 0)`
   is not eventually nonempty. -/
theorem exists_theorem1_redWins_nonvacuity_witness :
    ∃ (ω₁ ω₂ : ℤ × ℤ → SiteColor),
      ω₁ (1, 1) = .blue ∧ ω₁ (1, 2) = .red ∧
      (∀ coin : ℤ × ℤ → Bool, eventuallyRed (horizNbhd 1) (ballL1 2) 1 ω₁ coin (0, 0)) ∧
      (∀ coin : ℤ × ℤ → Bool,
        eventuallyBlue (horizNbhd 1) (ballL1 2) 1 ω₂ coin (0, 0) ∧
        ¬ eventuallyRed (horizNbhd 1) (ballL1 2) 1 ω₂ coin (0, 0)) ∧
      ∀ᵐ u ∂(growthMeasure 0 0),
        ¬ eventuallyNonempty {unitE1} (ballL1 1) 1 u.1 u.2 (0, 0) := by
  let ω₁ : ℤ × ℤ → SiteColor :=
    fun z ↦ if z = (1, 2) then .red else if z = (1, 1) then .blue else .empty
  let ω₂ : ℤ × ℤ → SiteColor := fun z ↦ if z = (0, 0) then .blue else .empty
  refine ⟨ω₁, ω₂, by simp [ω₁], by simp [ω₁], fun coin ↦ ?_, fun coin ↦ ?_, ?_⟩
  · refine eventuallyRed_of_red_box_no_blue_barrier (ρ := 2) (τ := 1) (X := 1) (Y := 2)
      (M_G := 5) (x := 1) (y := 2) (by decide) one_pos coin le_rfl le_rfl (by simp [ω₁])
      (by norm_num [Nat.floor_natCast]) (fun u _ ↦ by simp [ω₁]) ?_
    intro k _ hstrip
    have hblue_y : ∀ u y : ℤ, ω₁ (u, y) = .blue → y = 1 := fun u y h ↦ by
      dsimp only [ω₁] at h
      by_cases h1 : (u, y) = (1, 2)
      · simp [h1] at h
      · by_cases h2 : (u, y) = (1, 1)
        · exact (Prod.mk.inj h2).2
        · simp [h1, h2] at h
    obtain ⟨u0, _, hbu0⟩ := hstrip 0 (Finset.mem_range.mpr (by decide))
    obtain ⟨u1, _, hbu1⟩ := hstrip 1 (Finset.mem_range.mpr (by decide))
    have hk0 := hblue_y u0 ((k + 0 : ℕ) : ℤ) hbu0
    have hk1 := hblue_y u1 ((k + 1 : ℕ) : ℤ) hbu1
    omega
  · have hb : eventuallyBlue (horizNbhd 1) (ballL1 2) 1 ω₂ coin (0, 0) :=
      eventuallyBlue_of_init (by simp [ω₂])
    exact ⟨hb, fun hred ↦ not_eventuallyBlue_and_eventuallyRed one_pos ⟨hb, hred⟩⟩
  · have := isProbabilityMeasure_siteColorLaw (p := 0) (q := 0) le_rfl le_rfl (by norm_num)
    have := isProbabilityMeasure_initConfigMeasure (p := 0) (q := 0) le_rfl le_rfl (by norm_num)
    have hω_empty : ∀ᵐ ω ∂(initConfigMeasure 0 0), ∀ z : ℤ × ℤ, ω z = .empty := by
      rw [ae_all_iff]; intro z; rw [ae_iff]
      have hmeas : MeasurableSet {ω : ℤ × ℤ → SiteColor | ω z = .empty} :=
        (measurableSet_singleton SiteColor.empty).preimage (measurable_pi_apply z)
      have heval : initConfigMeasure 0 0 {ω : ℤ × ℤ → SiteColor | ω z = .empty} = 1 := by
        rw [show {ω : ℤ × ℤ → SiteColor | ω z = .empty} = (fun ω ↦ ω z) ⁻¹' {.empty} from rfl,
          ← Measure.map_apply (measurable_pi_apply z) (measurableSet_singleton _),
          initConfigMeasure_def, Measure.infinitePi_map_eval]
        simp [siteColorLaw_empty]
      rw [show {ω : ℤ × ℤ → SiteColor | ¬ ω z = .empty} =
          {ω : ℤ × ℤ → SiteColor | ω z = .empty}ᶜ from rfl,
        measure_compl hmeas (measure_ne_top _ _), measure_univ, heval, tsub_self]
    have hprod_empty : ∀ᵐ u ∂(growthMeasure 0 0), ∀ z : ℤ × ℤ, u.1 z = .empty := by
      rw [growthMeasure_def, ae_iff,
        show {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) | ¬ ∀ z : ℤ × ℤ, u.1 z = .empty} =
          {ω : ℤ × ℤ → SiteColor | ¬ ∀ z : ℤ × ℤ, ω z = .empty} ×ˢ Set.univ from by ext u; simp,
        Measure.prod_prod, measure_univ, mul_one, ← ae_iff]
      exact hω_empty
    filter_upwards [hprod_empty] with u hu hne
    rw [eventuallyNonempty_iff_eventuallyBlue_or_eventuallyRed] at hne
    rcases hne with ⟨t, ht, hblue⟩ | ⟨t, ht, hred⟩
    · obtain ⟨γ, hγ, hhead, _⟩ := exists_blue_chain_of_stateAt_eq_blue one_pos ht hblue
      rw [hu (γ.head hγ)] at hhead; exact absurd hhead (by decide)
    · obtain ⟨γ, hγ, hhead, _⟩ := exists_red_chain_of_stateAt_eq_red one_pos ht hred
      rw [hu (γ.head hγ)] at hhead; exact absurd hhead (by decide)

end Theorem1Part2AndRedWins

end Papers.arxiv_2405_14723
