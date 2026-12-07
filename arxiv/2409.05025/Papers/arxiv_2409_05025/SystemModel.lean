module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khai Doan, Marios Avgeris, Aris Leivadeas,
   Ioannis Lambadaris, Wonjae Shin, "Cooperative Learning-Based Framework for VNF Caching and
   Placement Optimization over Low Earth Orbit Satellite Networks", arXiv:2409.05025 (v1),
   https://arxiv.org/abs/2409.05025v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Section III: LEO Satellite Network Communication and Service Chain Model

This module formalizes Section III of Khai Doan, Marios Avgeris, Aris Leivadeas,
Ioannis Lambadaris, and Wonjae Shin, *Cooperative Learning-Based Framework for VNF Caching and
Placement Optimization over Low Earth Orbit Satellite Networks* (`arXiv:2409.05025v1`), under
standard Lean axioms.

## Main declarations

- `PeriodicLink`, `islIndicator`: periodic inter-satellite link (ISL) activity schedule
  $e_{v,u}(t) \in \{0, 1\}$ with active duration $\tau_{v,u} \le T_{v,u}$ and period $T_{v,u}$.
- `periodicWindowActive`, `periodicWindowLink`, `card_active_in_period`: square-wave periodic ISL
  model with $\tau$ consecutive active slots per period $T$, together with `fig1Link`, `ex2Link`,
  and `selfLink`.
- `LSNLinkGraph`, `networkPeriod`, `periodSlot`: symmetric, self-active ISL connectivity graph over
  $V$ satellites, system period $T = \mathrm{lcm}_{u,v} T_{u,v}$, and $1$-based period slot index
  $\zeta \in \{1, \ldots, T\}$.
- `ServiceChain`, `ServiceChain.vnfSet`, `LSNSpec`, `IsArrivalDist`: ordered service function
  chains (SFCs) with resource/execution-delay profiles, full LEO satellite network (LSN)
  specifications, and request-arrival probability distribution predicate.
- `ex1LSNSpec`, `ex2LSNSpec`: concrete two-satellite network specifications realizing the paper's
  illustrative examples and verifying joint non-vacuity.

## Source correspondence

- Section III-A (Communication Model), Fig. 1, Table I:
  `PeriodicLink`, `islIndicator`, `periodicWindowActive`, `card_active_in_period`, `fig1Link`,
  `selfLink`, `LSNLinkGraph`, `networkPeriod`, `networkPeriod_pos`, `period_dvd_networkPeriod`,
  `islActive_add_mul_period`, `islActive_add_networkPeriod`.
- Section III-B, III-C (SFCs, VNFs, Request Arrivals, Execution), Table I:
  `ServiceChain`, `ServiceChain.vnfSet`, `LSNSpec`, `LSNSpec.maxDelayTol`, `IsArrivalDist`.
- Section IV-A Examples 1 and 2: `ex2Link`, `ex1LSNSpec`, `ex2LSNSpec`,
  `isArrivalDist_ex1LSNSpec`, `isArrivalDist_ex2LSNSpec`, `networkPeriod_ex2LSNSpec`.
- Section IV-B slot wraparound $\zeta \in \{1, \ldots, T\}$ (after Eq. (16)): `periodSlot`,
  `one_le_periodSlot`, `periodSlot_le`, `periodSlot_add`, `islActive_periodSlot`.

## Formalization Notes

- Section IV-B (`arXiv:2409.05025v1`, line 594, after Eq. (16))
  computes the period-reduced slot index as
  $\zeta = t\,\mathbf{1}\{t < T\} + \mathrm{mod}(t, T)\,\mathbf{1}\{t \ge T\}$, while
  simultaneously requiring $1 \le \zeta \le T$. Whenever $t \ge T$ is a multiple of $T$, that
  formula produces $\zeta = 0 \notin \{1, \ldots, T\}$ (witnessed by
  `rawPeriodSlot_ex2_at_two`). The definition `periodSlot` uses the $1$-based wraparound
  $((t - 1) \bmod T) + 1$, which satisfies `1 ≤ periodSlot T t ≤ T` and preserves link activity
  (`islActive_periodSlot`).
-/

public section

namespace Papers.arxiv_2409_05025

open scoped BigOperators

section PeriodicLinks

/-- A discrete-time periodic inter-satellite link schedule on slots $t \ge 1$ with active window
duration `activeDur` and positive period `period`. -/
@[ext]
structure PeriodicLink where
  /-- Active duration $\tau_{v,u}$ (in time slots) within each period. -/
  activeDur : ℕ
  /-- Period $T_{v,u}$ (in time slots) of the link schedule. -/
  period : ℕ
  /-- Link activity indicator $e_{v,u}(t)$ at time slot $t$. -/
  active : ℕ → Bool
  /-- Active duration never exceeds the period. -/
  activeDur_le_period : activeDur ≤ period
  /-- Period is strictly positive. -/
  period_pos : 0 < period
  /-- Exact periodicity from time slot $1$ onward. -/
  periodic_from_one : ∀ t, 1 ≤ t → active (t + period) = active t

/-- Translating a slot $t \ge 1$ by any integer multiple $k \cdot T_{v,u}$ preserves link
activity. -/
lemma PeriodicLink.active_add_mul_period (L : PeriodicLink) {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    L.active (t + k * L.period) = L.active t := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [add_mul, one_mul, ← add_assoc, L.periodic_from_one _ (by omega), ih]

/-- Binary $\{0, 1\}$-valued indicator $e_{v,u}(t)$ of a periodic ISL schedule at slot $t$. -/
def islIndicator (L : PeriodicLink) (t : ℕ) : ℕ :=
  if L.active t then 1 else 0

/-- Unfolding formula for `islIndicator`. -/
lemma islIndicator_def (L : PeriodicLink) (t : ℕ) :
    islIndicator L t = if L.active t then 1 else 0 := by rfl

/-- Every value of `islIndicator` is at most $1$. -/
@[simp]
lemma islIndicator_le_one (L : PeriodicLink) (t : ℕ) : islIndicator L t ≤ 1 := by
  unfold islIndicator
  have _ := L.active t
  split_ifs <;> omega

/-- Every value of `islIndicator` belongs to $\{0, 1\}$. -/
lemma islIndicator_eq_zero_or_one (L : PeriodicLink) (t : ℕ) :
    islIndicator L t = 0 ∨ islIndicator L t = 1 := by
  unfold islIndicator
  have _ := L.active t
  split_ifs <;> simp

/-- `islIndicator L t` equals $1$ if and only if the link is active at slot $t$. -/
@[simp, grind =]
lemma islIndicator_eq_one_iff (L : PeriodicLink) (t : ℕ) :
    islIndicator L t = 1 ↔ L.active t := by
  unfold islIndicator
  cases L.active t <;> simp

/-- `islIndicator L t` equals $0$ if and only if the link is inactive at slot $t$. -/
@[simp, grind =]
lemma islIndicator_eq_zero_iff (L : PeriodicLink) (t : ℕ) :
    islIndicator L t = 0 ↔ ¬ L.active t := by
  unfold islIndicator
  cases L.active t <;> simp

/-- `islIndicator L t` is strictly positive if and only if the link is active at slot $t$. -/
@[simp]
lemma islIndicator_pos_iff (L : PeriodicLink) (t : ℕ) :
    0 < islIndicator L t ↔ L.active t := by
  unfold islIndicator
  cases L.active t <;> simp

/-- Periodicity of `islIndicator` from time slot $1$ onward. -/
lemma islIndicator_add_period (L : PeriodicLink) {t : ℕ} (ht : 1 ≤ t) :
    islIndicator L (t + L.period) = islIndicator L t := by
  simp [islIndicator, L.periodic_from_one t ht]

/-- Canonical square-wave periodic link activity that is active for `activeDur` consecutive
slots every `period` slots starting at `startSlot`. -/
@[expose] def periodicWindowActive (startSlot activeDur period t : ℕ) : Bool :=
  decide ((t + period - startSlot % period) % period < activeDur)

/-- Unfolding formula for `periodicWindowActive`. -/
lemma periodicWindowActive_def (startSlot activeDur period t : ℕ) :
    periodicWindowActive startSlot activeDur period t =
      decide ((t + period - startSlot % period) % period < activeDur) :=
  rfl

/-- Boolean evaluation characterization of `periodicWindowActive`. -/
@[grind =]
lemma periodicWindowActive_iff (startSlot activeDur period t : ℕ) :
    periodicWindowActive startSlot activeDur period t ↔
      (t + period - startSlot % period) % period < activeDur := by
  simp [periodicWindowActive]

/-- Exact periodicity of `periodicWindowActive` whenever `0 < period`. -/
lemma periodicWindowActive_add_period (startSlot activeDur period : ℕ) (hperiod : 0 < period)
    (t : ℕ) :
    periodicWindowActive startSlot activeDur period (t + period) =
      periodicWindowActive startSlot activeDur period t := by
  have hs : startSlot % period < period := Nat.mod_lt startSlot hperiod
  have hsub : t + period + period - startSlot % period =
      (t + period - startSlot % period) + period := by omega
  simp [periodicWindowActive, hsub, Nat.add_mod_right]

/-- In any contiguous period-length window `Finset.Icc a (a + period - 1)`, the number of
active slots of `periodicWindowActive` equals `activeDur`. -/
lemma card_active_in_period (startSlot activeDur period a : ℕ)
    (hperiod : 0 < period) (hactive : activeDur ≤ period) :
    ((Finset.Icc a (a + period - 1)).filter
      (fun t ↦ periodicWindowActive startSlot activeDur period t = true)).card = activeDur := by
  let s : ℕ := startSlot % period
  let g : ℕ → ℕ := fun t ↦ (t + period - s) % period
  let W : Finset ℕ := Finset.Icc a (a + period - 1)
  have hs : s ≤ period := Nat.le_of_lt (Nat.mod_lt startSlot hperiod)
  have hInj : Set.InjOn g (W : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    simp only [Finset.mem_coe, W, Finset.mem_Icc] at ht₁ ht₂
    suffices hle : ∀ u v : ℕ, a ≤ u → u ≤ v → v ≤ a + period - 1 → g u = g v → u = v by
      rcases le_total t₁ t₂ with h12 | h21
      · exact hle t₁ t₂ ht₁.1 h12 ht₂.2 hEq
      · exact (hle t₂ t₁ ht₂.1 h21 ht₁.2 hEq.symm).symm
    intro u v _ huv hv hg
    let x := u + period - s
    let d := v - u
    have hxd : v + period - s = x + d := by omega
    have hd_lt : d < period := by omega
    have hmod_eq : (x + d) % period = x % period := by
      simpa [g, x, d, hxd] using hg.symm
    have hdiv : x = period * (x / period) + x % period := (Nat.div_add_mod x period).symm
    have hr_lt : x % period < period := Nat.mod_lt x hperiod
    have hd_zero : d = 0 := by
      by_cases hsum : x % period + d < period
      · have h1 : (x + d) % period = x % period + d := by
          conv_lhs => rw [hdiv, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum]
        omega
      · have hsum' : x % period + d - period < period := by omega
        have hsum_eq : x % period + d = period * 1 + (x % period + d - period) := by omega
        have h1 : (x + d) % period = x % period + d - period := by
          conv_lhs =>
            rw [hdiv, add_assoc, hsum_eq, ← add_assoc, ← mul_add, Nat.mul_add_mod,
              Nat.mod_eq_of_lt hsum']
        omega
    omega
  have hImgAll : W.image g = Finset.range period := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨t, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hperiod)
    · rw [Finset.card_image_of_injOn hInj, Finset.card_range, Nat.card_Icc]
      omega
  let S : Finset ℕ := W.filter (fun t ↦ periodicWindowActive startSlot activeDur period t = true)
  have hInjS : Set.InjOn g (S : Set ℕ) := hInj.mono (Finset.filter_subset _ _)
  have hImgS : S.image g = Finset.range activeDur := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, S, periodicWindowActive_def,
      decide_eq_true_eq]
    constructor
    · rintro ⟨t, ⟨_, hlt⟩, rfl⟩
      exact hlt
    · intro hr
      have hrp : r ∈ Finset.range period := Finset.mem_range.mpr (lt_of_lt_of_le hr hactive)
      rw [← hImgAll, Finset.mem_image] at hrp
      rcases hrp with ⟨t, htW, hgt⟩
      have hgt' : (t + period - startSlot % period) % period = r := hgt
      exact ⟨t, ⟨htW, hgt'.symm ▸ hr⟩, hgt⟩
  calc
    S.card = (S.image g).card := (Finset.card_image_of_injOn hInjS).symm
    _ = (Finset.range activeDur).card := by rw [hImgS]
    _ = activeDur := Finset.card_range activeDur

/-- Bundle `periodicWindowActive` into a `PeriodicLink` given `activeDur ≤ period` and
`0 < period`. -/
@[expose] def periodicWindowLink (startSlot activeDur period : ℕ) (hactive : activeDur ≤ period)
    (hperiod : 0 < period) : PeriodicLink where
  activeDur := activeDur
  period := period
  active := periodicWindowActive startSlot activeDur period
  activeDur_le_period := hactive
  period_pos := hperiod
  periodic_from_one t _ := periodicWindowActive_add_period startSlot activeDur period hperiod t

/-- Canonical periodic ISL schedule with active duration $2$, period $3$, and initial active
slot $1$. -/
def fig1Link : PeriodicLink :=
  periodicWindowLink 1 2 3 (by decide) (by decide)

/-- Slot $1$ is active in `fig1Link`. -/
lemma fig1Link_active_one : fig1Link.active 1 = true := by decide

/-- Slot $2$ is active in `fig1Link`. -/
lemma fig1Link_active_two : fig1Link.active 2 = true := by decide

/-- Slot $3$ is inactive in `fig1Link`. -/
lemma fig1Link_active_three : fig1Link.active 3 = false := by decide

/-- Slot $4$ is active in `fig1Link`. -/
lemma fig1Link_active_four : fig1Link.active 4 = true := by decide

/-- Slot $5$ is active in `fig1Link`. -/
lemma fig1Link_active_five : fig1Link.active 5 = true := by decide

/-- Slot $6$ is inactive in `fig1Link`. -/
lemma fig1Link_active_six : fig1Link.active 6 = false := by decide

/-- Slot $7$ is active in `fig1Link`. -/
lemma fig1Link_active_seven : fig1Link.active 7 = true := by decide

/-- Two-slot periodic ISL schedule with active duration $1$, period $2$, and initial inactive
slot $1$. -/
@[expose] def ex2Link : PeriodicLink :=
  periodicWindowLink 2 1 2 (by decide) (by decide)

/-- Slot $1$ is inactive in `ex2Link`. -/
lemma ex2Link_active_one : ex2Link.active 1 = false := by decide

/-- Slot $2$ is active in `ex2Link`. -/
lemma ex2Link_active_two : ex2Link.active 2 = true := by decide

/-- Slot $3$ is inactive in `ex2Link`. -/
lemma ex2Link_active_three : ex2Link.active 3 = false := by decide

/-- Slot $4$ is active in `ex2Link`. -/
lemma ex2Link_active_four : ex2Link.active 4 = true := by decide

/-- Always-active self-link schedule with active duration $1$ and period $1$. -/
@[expose] def selfLink : PeriodicLink where
  activeDur := 1
  period := 1
  active := fun _ ↦ true
  activeDur_le_period := le_rfl
  period_pos := Nat.zero_lt_one
  periodic_from_one _ _ := rfl

/-- `selfLink` is active at every time slot. -/
@[simp]
lemma selfLink_active (t : ℕ) : selfLink.active t = true :=
  rfl

end PeriodicLinks

section LinkGraph

/-- Symmetric, self-active periodic ISL connectivity graph over $V$ satellites. -/
@[ext]
structure LSNLinkGraph (V : ℕ) where
  /-- Periodic ISL schedule assigned to each ordered pair of satellites. -/
  links : Fin V → Fin V → PeriodicLink
  /-- Self-links are active at every time slot. -/
  diag_active : ∀ v t, (links v v).active t = true
  /-- Link activity is symmetric between endpoints. -/
  symm_active : ∀ u v t, (links u v).active t = (links v u).active t

/-- Self-links in an `LSNLinkGraph` are always active. -/
@[simp]
lemma LSNLinkGraph.active_diag {V : ℕ} (G : LSNLinkGraph V) (v : Fin V) (t : ℕ) :
    (G.links v v).active t = true :=
  G.diag_active v t

/-- Link activity in an `LSNLinkGraph` is symmetric in its satellite arguments. -/
lemma LSNLinkGraph.active_symm {V : ℕ} (G : LSNLinkGraph V) (u v : Fin V) (t : ℕ) :
    (G.links u v).active t = (G.links v u).active t :=
  G.symm_active u v t

/-- Global system connectivity period $T = \mathrm{lcm}_{u,v} T_{u,v}$. -/
@[expose] def networkPeriod {V : ℕ} (G : LSNLinkGraph V) : ℕ :=
  Finset.univ.lcm (fun p : Fin V × Fin V ↦ (G.links p.1 p.2).period)

/-- Unfolding formula for `networkPeriod`. -/
lemma networkPeriod_def {V : ℕ} (G : LSNLinkGraph V) :
    networkPeriod G = Finset.univ.lcm (fun p : Fin V × Fin V ↦ (G.links p.1 p.2).period) :=
  rfl

/-- Every pairwise link period divides `networkPeriod G`. -/
lemma period_dvd_networkPeriod {V : ℕ} (G : LSNLinkGraph V) (u v : Fin V) :
    (G.links u v).period ∣ networkPeriod G := by
  rw [networkPeriod_def G]
  exact Finset.dvd_lcm (Finset.mem_univ (u, v))

/-- `networkPeriod G` is strictly positive for every `LSNLinkGraph G`. -/
lemma networkPeriod_pos {V : ℕ} (G : LSNLinkGraph V) :
    0 < networkPeriod G := by
  apply Nat.pos_of_ne_zero
  rw [networkPeriod, Finset.lcm_ne_zero_iff]
  intro p _
  exact (G.links p.1 p.2).period_pos.ne'

/-- Shifting a slot $t \ge 1$ by $k \cdot T_{u,v}$ preserves $(u,v)$-ISL activity. -/
lemma islActive_add_mul_period {V : ℕ} (G : LSNLinkGraph V) (u v : Fin V) {t : ℕ} (ht : 1 ≤ t)
    (k : ℕ) :
    (G.links u v).active (t + k * (G.links u v).period) = (G.links u v).active t :=
  (G.links u v).active_add_mul_period ht k

/-- Every ISL in an `LSNLinkGraph` is periodic with period `networkPeriod G` on $t \ge 1$. -/
lemma islActive_add_networkPeriod {V : ℕ} (G : LSNLinkGraph V) (u v : Fin V) {t : ℕ}
    (ht : 1 ≤ t) :
    (G.links u v).active (t + networkPeriod G) = (G.links u v).active t := by
  rcases period_dvd_networkPeriod G u v with ⟨k, hk⟩
  rw [hk, mul_comm]
  exact islActive_add_mul_period G u v ht k

/-- Shifting a slot $t \ge 1$ by any multiple $k \cdot T$ of `networkPeriod G` preserves
$(u,v)$-ISL activity. -/
lemma islActive_add_mul_networkPeriod {V : ℕ} (G : LSNLinkGraph V) (u v : Fin V) {t : ℕ}
    (ht : 1 ≤ t) (k : ℕ) :
    (G.links u v).active (t + k * networkPeriod G) = (G.links u v).active t := by
  rcases period_dvd_networkPeriod G u v with ⟨m, hm⟩
  rw [hm, mul_comm (G.links u v).period m, ← mul_assoc]
  exact islActive_add_mul_period G u v ht (k * m)

/-- Every $\{0, 1\}$-valued ISL indicator is periodic with period `networkPeriod G` on $t \ge 1$. -/
lemma islIndicator_add_networkPeriod {V : ℕ} (G : LSNLinkGraph V) (u v : Fin V) {t : ℕ}
    (ht : 1 ≤ t) :
    islIndicator (G.links u v) (t + networkPeriod G) = islIndicator (G.links u v) t := by
  simp [islIndicator, islActive_add_networkPeriod G u v ht]

/-- One-based slot index $\zeta \in \{1, \ldots, T\}$ corresponding to time slot $t \ge 1$ modulo
period $T > 0$ (returning $0$ when $T = 0$). -/
@[expose] def periodSlot (T t : ℕ) : ℕ :=
  if T = 0 then 0 else ((t - 1) % T) + 1

/-- Unfolding formula for `periodSlot`. -/
lemma periodSlot_def (T t : ℕ) :
    periodSlot T t = if T = 0 then 0 else ((t - 1) % T) + 1 :=
  rfl

/-- For any positive period $T$, `periodSlot T t` is at least $1$. -/
lemma one_le_periodSlot {T : ℕ} (hT : 0 < T) (t : ℕ) : 1 ≤ periodSlot T t := by
  simp [periodSlot, hT.ne']

/-- For any positive period $T$, `periodSlot T t` is at most $T$. -/
lemma periodSlot_le {T : ℕ} (hT : 0 < T) (t : ℕ) : periodSlot T t ≤ T := by
  simp only [periodSlot, hT.ne', ↓reduceIte]
  exact Nat.succ_le_of_lt (Nat.mod_lt _ hT)

/-- On slots $t \ge 1$ with $T > 0$, adding $T$ leaves `periodSlot T t` invariant. -/
lemma periodSlot_add {T : ℕ} (hT : 0 < T) {t : ℕ} (ht : 1 ≤ t) :
    periodSlot T (t + T) = periodSlot T t := by
  simp only [periodSlot, hT.ne', ↓reduceIte]
  have hsub : t + T - 1 = t - 1 + T := by omega
  rw [hsub, Nat.add_mod_right]

/-- Within the first period $1 \le t \le T$, `periodSlot T t` equals $t$. -/
lemma periodSlot_eq_self {T t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ T) : periodSlot T t = t := by
  have hT : 0 < T := lt_of_lt_of_le ht1 ht2
  simp only [periodSlot, hT.ne', ↓reduceIte]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- For any slot $t \ge 1$, every ISL has the same activity at $t$ and at the reduced slot
`periodSlot (networkPeriod G) t`. -/
lemma islActive_periodSlot {V : ℕ} (G : LSNLinkGraph V) (u v : Fin V) {t : ℕ} (ht : 1 ≤ t) :
    (G.links u v).active t = (G.links u v).active (periodSlot (networkPeriod G) t) := by
  have hT : 0 < networkPeriod G := networkPeriod_pos G
  have h1 : 1 ≤ periodSlot (networkPeriod G) t := one_le_periodSlot hT t
  have hdecomp :
      t = periodSlot (networkPeriod G) t + ((t - 1) / networkPeriod G) * networkPeriod G := by
    simp only [periodSlot, hT.ne', ↓reduceIte]
    have hdiv := Nat.mod_add_div (t - 1) (networkPeriod G)
    rw [mul_comm] at hdiv
    omega
  conv_lhs => rw [hdecomp]
  exact islActive_add_mul_networkPeriod G u v h1 ((t - 1) / networkPeriod G)

/-- Literal piecewise remainder formula for the period-reduced slot index, returning $0$ at
positive multiples of $T$. -/
def rawPeriodSlot (T t : ℕ) : ℕ :=
  if t < T then t else t % T

end LinkGraph

section ServiceChainsAndSpec

/-- An ordered service function chain (SFC) over $V$ satellites and $F_{\mathrm{cnt}}$ available
VNF types, recording the VNF sequence, delay tolerance $D_h$, resource demands $q^h_f, g^h_f$,
and per-satellite execution times $d^h_{f,v}$. -/
structure ServiceChain (V F_cnt : ℕ) where
  /-- Ordered list of VNF types comprising the chain. -/
  vnfs : List (Fin F_cnt)
  /-- Every SFC consists of at least one VNF. -/
  vnfs_nonempty : vnfs ≠ []
  /-- End-to-end delay tolerance $D_h$ (in time slots). -/
  delayTol : ℕ
  /-- Delay tolerance is strictly positive. -/
  delayTol_pos : 0 < delayTol
  /-- Computational resource demand $q^h_f$ of the $f$-th VNF. -/
  compReq : Fin vnfs.length → ℕ
  /-- Storage resource demand $g^h_f$ for the output of the $f$-th VNF. -/
  storReq : Fin vnfs.length → ℕ
  /-- Execution duration $d^h_{f,v}$ (in time slots) of the $f$-th VNF on satellite $v$. -/
  execTime : Fin vnfs.length → Fin V → ℕ
  /-- Every VNF execution takes at least one time slot. -/
  execTime_pos : ∀ f v, 0 < execTime f v

/-- Length $l_h$ of a service function chain. -/
def ServiceChain.length {V F_cnt : ℕ} (chain : ServiceChain V F_cnt) : ℕ :=
  chain.vnfs.length

/-- Every `ServiceChain` has strictly positive length. -/
lemma ServiceChain.length_pos {V F_cnt : ℕ} (chain : ServiceChain V F_cnt) :
    0 < chain.vnfs.length :=
  List.length_pos_of_ne_nil chain.vnfs_nonempty

/-- The finite set $\mathbb{S}_h$ of VNF types occurring in `chain`. -/
@[expose] def ServiceChain.vnfSet {V F_cnt : ℕ} (chain : ServiceChain V F_cnt) :
    Finset (Fin F_cnt) :=
  chain.vnfs.toFinset

/-- Unfolding formula for `ServiceChain.vnfSet`. -/
lemma ServiceChain.vnfSet_def {V F_cnt : ℕ} (chain : ServiceChain V F_cnt) :
    chain.vnfSet = chain.vnfs.toFinset :=
  rfl

/-- Membership characterization for `ServiceChain.vnfSet`. -/
@[simp, grind =]
lemma ServiceChain.mem_vnfSet_iff {V F_cnt : ℕ} (chain : ServiceChain V F_cnt) (F : Fin F_cnt) :
    F ∈ chain.vnfSet ↔ F ∈ chain.vnfs := by
  rw [ServiceChain.vnfSet_def chain]
  exact List.mem_toFinset

/-- Every `ServiceChain` has a nonempty VNF set $\mathbb{S}_h$. -/
lemma ServiceChain.vnfSet_nonempty {V F_cnt : ℕ} (chain : ServiceChain V F_cnt) :
    chain.vnfSet.Nonempty := by
  obtain ⟨F, hF⟩ := List.exists_mem_of_ne_nil _ chain.vnfs_nonempty
  exact ⟨F, (chain.mem_vnfSet_iff F).mpr hF⟩

/-- Every positional VNF in `chain.vnfs` belongs to `chain.vnfSet`. -/
lemma ServiceChain.vnf_get_mem_vnfSet {V F_cnt : ℕ} (chain : ServiceChain V F_cnt)
    (f : Fin chain.vnfs.length) : chain.vnfs[f] ∈ chain.vnfSet :=
  (chain.mem_vnfSet_iff _).mpr (List.getElem_mem f.isLt)

/-- Full specification of a Low Earth Orbit satellite network (LSN): satellite capacities,
periodic ISL graph, supported SFC catalog, pre-installed VNF caches, request-arrival
probabilities, and rejection penalty cost. -/
structure LSNSpec where
  /-- Number of satellites $V$. -/
  satCount : ℕ
  /-- At least one satellite is present. -/
  satCount_pos : 0 < satCount
  /-- Number of VNF types $F$. -/
  vnfCount : ℕ
  /-- At least one VNF type is available. -/
  vnfCount_pos : 0 < vnfCount
  /-- Number of supported SFC types $H$. -/
  sfcCount : ℕ
  /-- At least one SFC type is supported. -/
  sfcCount_pos : 0 < sfcCount
  /-- Computational capacity $R_v$ of each satellite $v$. -/
  compCap : Fin satCount → ℕ
  /-- Storage capacity $Z_v$ of each satellite $v$. -/
  storCap : Fin satCount → ℕ
  /-- Periodic ISL connectivity graph of the LSN. -/
  graph : LSNLinkGraph satCount
  /-- Supported SFC catalog indexed by $h \in \mathrm{Fin}\,H$. -/
  chains : Fin sfcCount → ServiceChain satCount vnfCount
  /-- Set $\mathbb{F}_v$ of VNFs cached on each satellite $v$. -/
  cached : Fin satCount → Finset (Fin vnfCount)
  /-- Per-slot probability $\mu$ that a service request arrives. -/
  reqProb : ℝ
  /-- Conditional distribution $\mu^r_v$ of the requester satellite $v$. -/
  requesterProb : Fin satCount → ℝ
  /-- Conditional distribution $\mu^s_h$ of the requested SFC $h$. -/
  sfcProb : Fin sfcCount → ℝ
  /-- Penalty cost $C_p$ incurred upon rejecting a request. -/
  penaltyCost : ℝ

/-- Every `LSNSpec` has nonzero satellite count. -/
instance (spec : LSNSpec) : NeZero spec.satCount := ⟨spec.satCount_pos.ne'⟩

/-- Every `LSNSpec` has nonzero VNF count. -/
instance (spec : LSNSpec) : NeZero spec.vnfCount := ⟨spec.vnfCount_pos.ne'⟩

/-- Every `LSNSpec` has nonzero SFC count. -/
instance (spec : LSNSpec) : NeZero spec.sfcCount := ⟨spec.sfcCount_pos.ne'⟩

/-- Largest end-to-end delay tolerance $K = \max_{h \in \mathbb{H}} D_h$ across all supported
SFCs in `spec`. -/
@[expose] def LSNSpec.maxDelayTol (spec : LSNSpec) : ℕ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, spec.sfcCount_pos⟩⟩)
    (fun h ↦ (spec.chains h).delayTol)

/-- Unfolding formula for `LSNSpec.maxDelayTol`. -/
lemma LSNSpec.maxDelayTol_def (spec : LSNSpec) :
    spec.maxDelayTol =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, spec.sfcCount_pos⟩⟩)
        (fun h ↦ (spec.chains h).delayTol) :=
  rfl

/-- Every SFC delay tolerance $D_h$ is bounded above by `spec.maxDelayTol`. -/
lemma LSNSpec.delayTol_le_maxDelayTol (spec : LSNSpec) (h : Fin spec.sfcCount) :
    (spec.chains h).delayTol ≤ spec.maxDelayTol :=
  Finset.le_sup' (fun h ↦ (spec.chains h).delayTol) (Finset.mem_univ h)

/-- `LSNSpec.maxDelayTol` is strictly positive. -/
lemma LSNSpec.maxDelayTol_pos (spec : LSNSpec) : 0 < spec.maxDelayTol :=
  lt_of_lt_of_le (spec.chains ⟨0, spec.sfcCount_pos⟩).delayTol_pos
    (spec.delayTol_le_maxDelayTol ⟨0, spec.sfcCount_pos⟩)

/-- Predicate asserting that `spec` has a valid stochastic request-arrival model: $\mu \in [0, 1]$
and both $\mu^r$ and $\mu^s$ are finite probability distributions. -/
def IsArrivalDist (spec : LSNSpec) : Prop :=
  spec.reqProb ∈ Set.Icc 0 1 ∧
    ProbabilityTheory.IsProbDist spec.requesterProb ∧
    ProbabilityTheory.IsProbDist spec.sfcProb

/-- Unfolding formula for `IsArrivalDist`. -/
lemma isArrivalDist_def (spec : LSNSpec) :
    IsArrivalDist spec =
      (spec.reqProb ∈ Set.Icc 0 1 ∧
        ProbabilityTheory.IsProbDist spec.requesterProb ∧
        ProbabilityTheory.IsProbDist spec.sfcProb) := by rfl

/-- Characterization of `IsArrivalDist` in terms of $\mu \in [0, 1]$ and finite probability
distributions $\mu^r$ and $\mu^s$. -/
@[grind =]
lemma isArrivalDist_iff (spec : LSNSpec) :
    IsArrivalDist spec ↔
      spec.reqProb ∈ Set.Icc 0 1 ∧
        ProbabilityTheory.IsProbDist spec.requesterProb ∧
        ProbabilityTheory.IsProbDist spec.sfcProb := by rfl

/-- Under `IsArrivalDist spec`, the arrival probability $\mu$ is nonnegative. -/
lemma IsArrivalDist.reqProb_nonneg {spec : LSNSpec} (h : IsArrivalDist spec) :
    0 ≤ spec.reqProb :=
  h.1.1

/-- Under `IsArrivalDist spec`, the arrival probability $\mu$ is at most $1$. -/
lemma IsArrivalDist.reqProb_le_one {spec : LSNSpec} (h : IsArrivalDist spec) :
    spec.reqProb ≤ 1 :=
  h.1.2

/-- Under `IsArrivalDist spec`, `spec.requesterProb` is a probability distribution. -/
lemma IsArrivalDist.requesterProb_dist {spec : LSNSpec} (h : IsArrivalDist spec) :
    ProbabilityTheory.IsProbDist spec.requesterProb :=
  h.2.1

/-- Under `IsArrivalDist spec`, `spec.sfcProb` is a probability distribution. -/
lemma IsArrivalDist.sfcProb_dist {spec : LSNSpec} (h : IsArrivalDist spec) :
    ProbabilityTheory.IsProbDist spec.sfcProb :=
  h.2.2

end ServiceChainsAndSpec

section Examples

/-- Two-satellite LSN specification with $V = 2$, $F = 2$, $H = 1$, always-active links, and
disjoint cached VNFs $\{0\}$ on satellite $0$ and $\{1\}$ on satellite $1$. -/
@[expose] noncomputable def ex1LSNSpec : LSNSpec where
  satCount := 2
  satCount_pos := by decide
  vnfCount := 2
  vnfCount_pos := by decide
  sfcCount := 1
  sfcCount_pos := by decide
  compCap := fun _ ↦ 2
  storCap := fun _ ↦ 2
  graph :=
    { links := fun _ _ ↦ selfLink
      diag_active := fun _ _ ↦ rfl
      symm_active := fun _ _ _ ↦ rfl }
  chains := fun _ ↦
    { vnfs := [0, 1]
      vnfs_nonempty := by decide
      delayTol := 4
      delayTol_pos := by decide
      compReq := fun _ ↦ 1
      storReq := fun _ ↦ 1
      execTime := fun _ _ ↦ 1
      execTime_pos := fun _ _ ↦ by decide }
  cached := fun v ↦ if v = 0 then {0} else {1}
  reqProb := 9 / 10
  requesterProb := fun _ ↦ 1 / 2
  sfcProb := fun _ ↦ 1
  penaltyCost := 100

/-- Satellite $0$ caches `{0}` in `ex1LSNSpec`. -/
lemma ex1LSNSpec_cached_zero : ex1LSNSpec.cached 0 = {0} := by rfl

/-- Satellite $1$ caches `{1}` in `ex1LSNSpec`. -/
lemma ex1LSNSpec_cached_one : ex1LSNSpec.cached 1 = {1} := by rfl

/-- `ex1LSNSpec` has $2$ satellites. -/
lemma ex1LSNSpec_satCount : ex1LSNSpec.satCount = 2 := by rfl

/-- `ex1LSNSpec` has $2$ VNF types. -/
lemma ex1LSNSpec_vnfCount : ex1LSNSpec.vnfCount = 2 := by rfl

/-- `ex1LSNSpec` has $1$ SFC type. -/
lemma ex1LSNSpec_sfcCount : ex1LSNSpec.sfcCount = 1 := by rfl

/-- Every satellite in `ex1LSNSpec` has computational capacity $2$. -/
lemma ex1LSNSpec_compCap (v : Fin ex1LSNSpec.satCount) : ex1LSNSpec.compCap v = 2 := by rfl

/-- Every satellite in `ex1LSNSpec` has storage capacity $2$. -/
lemma ex1LSNSpec_storCap (v : Fin ex1LSNSpec.satCount) : ex1LSNSpec.storCap v = 2 := by rfl

/-- Every ISL in `ex1LSNSpec` is `selfLink`. -/
lemma ex1LSNSpec_graph_links (u v : Fin ex1LSNSpec.satCount) :
    ex1LSNSpec.graph.links u v = selfLink := by rfl

/-- The SFC in `ex1LSNSpec` has length $2$. -/
lemma ex1LSNSpec_chains_length (h : Fin ex1LSNSpec.sfcCount) :
    (ex1LSNSpec.chains h).vnfs.length = 2 := by rfl

/-- The VNF type indices of the SFC in `ex1LSNSpec` are `[0, 1]`. -/
lemma ex1LSNSpec_chains_vnfs_val (h : Fin ex1LSNSpec.sfcCount) :
    (ex1LSNSpec.chains h).vnfs.map Fin.val = [0, 1] := by rfl

/-- The delay tolerance of the SFC in `ex1LSNSpec` is $4$. -/
lemma ex1LSNSpec_chains_delayTol (h : Fin ex1LSNSpec.sfcCount) :
    (ex1LSNSpec.chains h).delayTol = 4 := by rfl

/-- Each VNF of `ex1LSNSpec` has unit computational demand. -/
lemma ex1LSNSpec_chains_compReq (h : Fin ex1LSNSpec.sfcCount)
    (f : Fin (ex1LSNSpec.chains h).vnfs.length) :
    (ex1LSNSpec.chains h).compReq f = 1 := by rfl

/-- Each VNF of `ex1LSNSpec` has unit storage demand. -/
lemma ex1LSNSpec_chains_storReq (h : Fin ex1LSNSpec.sfcCount)
    (f : Fin (ex1LSNSpec.chains h).vnfs.length) :
    (ex1LSNSpec.chains h).storReq f = 1 := by rfl

/-- Each VNF of `ex1LSNSpec` takes $1$ slot on every satellite. -/
lemma ex1LSNSpec_chains_execTime (h : Fin ex1LSNSpec.sfcCount)
    (f : Fin (ex1LSNSpec.chains h).vnfs.length) (v : Fin ex1LSNSpec.satCount) :
    (ex1LSNSpec.chains h).execTime f v = 1 := by rfl

/-- Cached VNFs on satellite `v` in `ex1LSNSpec`. -/
lemma ex1LSNSpec_cached (v : Fin ex1LSNSpec.satCount) :
    ex1LSNSpec.cached v = if v = 0 then {0} else {1} := by rfl

/-- Rejection penalty cost in `ex1LSNSpec`. -/
lemma ex1LSNSpec_penaltyCost : ex1LSNSpec.penaltyCost = 100 := by rfl

/-- Arrival probability in `ex1LSNSpec`. -/
lemma ex1LSNSpec_reqProb : ex1LSNSpec.reqProb = 9 / 10 := by rfl

/-- Requester distribution in `ex1LSNSpec`. -/
lemma ex1LSNSpec_requesterProb (v : Fin ex1LSNSpec.satCount) :
    ex1LSNSpec.requesterProb v = 1 / 2 := by rfl

/-- SFC distribution in `ex1LSNSpec`. -/
lemma ex1LSNSpec_sfcProb (h : Fin ex1LSNSpec.sfcCount) :
    ex1LSNSpec.sfcProb h = 1 := by rfl

/-- `ex1LSNSpec` satisfies `IsArrivalDist`. -/
lemma isArrivalDist_ex1LSNSpec : IsArrivalDist ex1LSNSpec := by
  rw [isArrivalDist_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [ex1LSNSpec]; norm_num
  · dsimp only [ex1LSNSpec]; norm_num
  · rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by dsimp only [ex1LSNSpec]; norm_num, ?_⟩
    change ∑ _ : Fin 2, (1 / 2 : ℝ) = 1
    simp
  · rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by dsimp only [ex1LSNSpec]; norm_num, ?_⟩
    change ∑ _ : Fin 1, (1 : ℝ) = 1
    simp

/-- Two-satellite LSN specification with $V = 2$, $F = 4$, $H = 2$, capacities $R = 2, Z = 3$,
delay tolerances $D_1 = 6, D_2 = 7$, unit demands and execution times, two-slot periodic ISL
(`ex2Link`), and complementary cached VNFs `{1}` on satellite $0$ and `{0}` on satellite $1$. -/
@[expose] noncomputable def ex2LSNSpec : LSNSpec where
  satCount := 2
  satCount_pos := by decide
  vnfCount := 4
  vnfCount_pos := by decide
  sfcCount := 2
  sfcCount_pos := by decide
  compCap := fun _ ↦ 2
  storCap := fun _ ↦ 3
  graph :=
    { links := fun u v ↦ if u = v then selfLink else ex2Link
      diag_active := fun v _ ↦ by simp
      symm_active := fun u v _ ↦ by
        by_cases huv : u = v
        · simp [huv]
        · have hvu : v ≠ u := fun h ↦ huv h.symm
          simp [huv, hvu] }
  chains := fun h ↦
    if h = 0 then
      { vnfs := [0, 1]
        vnfs_nonempty := by decide
        delayTol := 6
        delayTol_pos := by decide
        compReq := fun _ ↦ 1
        storReq := fun _ ↦ 1
        execTime := fun _ _ ↦ 1
        execTime_pos := fun _ _ ↦ by decide }
    else
      { vnfs := [2, 3]
        vnfs_nonempty := by decide
        delayTol := 7
        delayTol_pos := by decide
        compReq := fun _ ↦ 1
        storReq := fun _ ↦ 1
        execTime := fun _ _ ↦ 1
        execTime_pos := fun _ _ ↦ by decide }
  cached := fun v ↦ if v = 0 then {1} else {0}
  reqProb := 9 / 10
  requesterProb := fun _ ↦ 1 / 2
  sfcProb := fun _ ↦ 1 / 2
  penaltyCost := 100

/-- Satellite $0$ caches `{1}` in `ex2LSNSpec`. -/
lemma ex2LSNSpec_cached_zero : ex2LSNSpec.cached 0 = {1} := by rfl

/-- Satellite $1$ caches `{0}` in `ex2LSNSpec`. -/
lemma ex2LSNSpec_cached_one : ex2LSNSpec.cached 1 = {0} := by rfl

/-- `ex2LSNSpec` has $2$ satellites. -/
lemma ex2LSNSpec_satCount : ex2LSNSpec.satCount = 2 := by rfl

/-- `ex2LSNSpec` has $4$ VNF types. -/
lemma ex2LSNSpec_vnfCount : ex2LSNSpec.vnfCount = 4 := by rfl

/-- `ex2LSNSpec` has $2$ SFC types. -/
lemma ex2LSNSpec_sfcCount : ex2LSNSpec.sfcCount = 2 := by rfl

/-- Every satellite in `ex2LSNSpec` has computational capacity $2$. -/
lemma ex2LSNSpec_compCap (v : Fin ex2LSNSpec.satCount) : ex2LSNSpec.compCap v = 2 := by rfl

/-- Every satellite in `ex2LSNSpec` has storage capacity $3$. -/
lemma ex2LSNSpec_storCap (v : Fin ex2LSNSpec.satCount) : ex2LSNSpec.storCap v = 3 := by rfl

/-- Self-links in `ex2LSNSpec` equal `selfLink`. -/
lemma ex2LSNSpec_graph_links_eq (u v : Fin ex2LSNSpec.satCount) (h : u = v) :
    ex2LSNSpec.graph.links u v = selfLink := by
  dsimp only [ex2LSNSpec]
  exact ite_eq_left h

/-- Distinct-satellite ISLs in `ex2LSNSpec` equal `ex2Link`. -/
lemma ex2LSNSpec_graph_links_ne (u v : Fin ex2LSNSpec.satCount) (h : u ≠ v) :
    ex2LSNSpec.graph.links u v = ex2Link := by
  dsimp only [ex2LSNSpec]
  exact ite_eq_right h

/-- SFC `0` in `ex2LSNSpec` has length $2$. -/
lemma ex2LSNSpec_chains_zero_length : (ex2LSNSpec.chains 0).vnfs.length = 2 := by rfl

/-- SFC `0` in `ex2LSNSpec` has VNF index list `[0, 1]`. -/
lemma ex2LSNSpec_chains_zero_vnfs_val :
    (ex2LSNSpec.chains 0).vnfs.map Fin.val = [0, 1] := by rfl

/-- SFC `0` in `ex2LSNSpec` has delay tolerance $6$. -/
lemma ex2LSNSpec_chains_zero_delayTol : (ex2LSNSpec.chains 0).delayTol = 6 := by rfl

/-- Each VNF of SFC `0` in `ex2LSNSpec` has unit computational demand. -/
lemma ex2LSNSpec_chains_zero_compReq (f : Fin (ex2LSNSpec.chains 0).vnfs.length) :
    (ex2LSNSpec.chains 0).compReq f = 1 := by rfl

/-- Each VNF of SFC `0` in `ex2LSNSpec` has unit storage demand. -/
lemma ex2LSNSpec_chains_zero_storReq (f : Fin (ex2LSNSpec.chains 0).vnfs.length) :
    (ex2LSNSpec.chains 0).storReq f = 1 := by rfl

/-- Each VNF of SFC `0` in `ex2LSNSpec` takes $1$ slot on every satellite. -/
lemma ex2LSNSpec_chains_zero_execTime (f : Fin (ex2LSNSpec.chains 0).vnfs.length)
    (v : Fin ex2LSNSpec.satCount) : (ex2LSNSpec.chains 0).execTime f v = 1 := by rfl

/-- Cached VNFs on satellite `v` in `ex2LSNSpec`. -/
lemma ex2LSNSpec_cached (v : Fin ex2LSNSpec.satCount) :
    ex2LSNSpec.cached v = if v = 0 then {1} else {0} := by rfl

/-- Rejection penalty cost in `ex2LSNSpec`. -/
lemma ex2LSNSpec_penaltyCost : ex2LSNSpec.penaltyCost = 100 := by rfl

/-- Arrival probability in `ex2LSNSpec`. -/
lemma ex2LSNSpec_reqProb : ex2LSNSpec.reqProb = 9 / 10 := by rfl

/-- Requester distribution in `ex2LSNSpec`. -/
lemma ex2LSNSpec_requesterProb (v : Fin ex2LSNSpec.satCount) :
    ex2LSNSpec.requesterProb v = 1 / 2 := by rfl

/-- SFC distribution in `ex2LSNSpec`. -/
lemma ex2LSNSpec_sfcProb (h : Fin ex2LSNSpec.sfcCount) :
    ex2LSNSpec.sfcProb h = 1 / 2 := by rfl

/-- `ex2LSNSpec` satisfies `IsArrivalDist`. -/
lemma isArrivalDist_ex2LSNSpec : IsArrivalDist ex2LSNSpec := by
  rw [isArrivalDist_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [ex2LSNSpec]; norm_num
  · dsimp only [ex2LSNSpec]; norm_num
  · rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by dsimp only [ex2LSNSpec]; norm_num, ?_⟩
    change ∑ _ : Fin 2, (1 / 2 : ℝ) = 1
    simp
  · rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by dsimp only [ex2LSNSpec]; norm_num, ?_⟩
    change ∑ _ : Fin 2, (1 / 2 : ℝ) = 1
    simp

/-- The system connectivity period of `ex2LSNSpec` equals $2$. -/
lemma networkPeriod_ex2LSNSpec : networkPeriod ex2LSNSpec.graph = 2 := by
  apply Nat.dvd_antisymm
  · rw [networkPeriod_def, Finset.lcm_dvd_iff]
    intro p _
    dsimp only [ex2LSNSpec]
    split_ifs
    · simp [selfLink]
    · simp [ex2Link, periodicWindowLink]
  · have h := period_dvd_networkPeriod ex2LSNSpec.graph (0 : Fin 2) (1 : Fin 2)
    have hne : (0 : Fin 2) ≠ 1 := by decide
    have h2 : (ex2LSNSpec.graph.links (0 : Fin 2) (1 : Fin 2)).period = 2 := by
      dsimp only [ex2LSNSpec]
      split_ifs with heq
      · exact absurd heq hne
      · rfl
    rwa [h2] at h

/-- The maximum delay tolerance of `ex2LSNSpec` equals $7$. -/
lemma maxDelayTol_ex2LSNSpec : ex2LSNSpec.maxDelayTol = 7 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun h _ ↦ ?_
    dsimp only [ex2LSNSpec]
    split_ifs <;> decide
  · exact ex2LSNSpec.delayTol_le_maxDelayTol 1

/-- Counterexample showing `rawPeriodSlot` evaluates to $0 \notin \{1, 2\}$ at slot $t = 2$ for
`ex2LSNSpec`. -/
lemma rawPeriodSlot_ex2_at_two : rawPeriodSlot (networkPeriod ex2LSNSpec.graph) 2 = 0 := by
  rw [networkPeriod_ex2LSNSpec, rawPeriodSlot]
  decide

end Examples

end Papers.arxiv_2409_05025
